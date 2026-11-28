"""Adversarial ledger tests. Successful hypothetical human/owner records are fixtures only."""
import copy
import json
import shutil
import tempfile
import unittest
from pathlib import Path
from validate import AXES,evaluate,evidence_paths,fingerprint,qualify,sha


ROOT=Path(__file__).resolve().parent
class GateTests(unittest.TestCase):
    def setUp(self):
        self.c=json.loads((ROOT/'example-claims.json').read_text())['claims'][0]
        self.c.pop('asserted')
        self.l=json.loads((ROOT/'evidence-ledger.json').read_text())
        self.d=tempfile.TemporaryDirectory();self.addCleanup(self.d.cleanup)
        self.root=Path(self.d.name)
        shutil.copytree(ROOT/'evidence',self.root/'evidence')
        self.files=evidence_paths(self.root,self.l)
        self.events=self.l['receipts']

    def result(self):
        return qualify(self.c,self.l,self.files)

    def new(self,name,kind,actor,**kw):
        self.events[name]=dict(kind=kind,actor=actor,objects=['source'],claim_fingerprint=fingerprint(self.c),**kw)
        self.c['receipts'].append(name)

    def hypothetical_source(self,polarity='PROOF'):
        # Replace all claim-scope attestations by explicitly marked test fixtures for the positive policy branch.
        self.c['id']='fixture.source.'+polarity;self.c['proposition']='Test fixture for a complete verified '+polarity.lower()
        for e in self.events.values():e['claim_fingerprint']=fingerprint(self.c)
        self.events['math']['finding']='SUPPORTED' if polarity=='PROOF' else 'REFUTED'
        self.events['semantic']['relation']='EXACT'
        self.events['model-proof'].update(scope='SOURCE',polarity=polarity)
        self.events['independent-model-replay']['scope']='SOURCE'
        self.new('prior','history','prior_checker',finding='PRIOR_RESULT',source='fixture cited prior work',extent='Same proposition')
        self.l['actors']['prior_checker']={'principal':'fixture.hist','kind':'agent','roles':['historian']}

    def hypothetical_review(self,polarity='PROOF'):
        self.l['actors']['person']={'principal':'fixture.person','kind':'human','roles':['human_reviewer'],
                                     'display_name':'Example Reviewer (test only)','identity_evidence':'external test fixture'}
        self.new('review','human','person',scope='SOURCE',polarity=polarity,decision='APPROVED',record_url='https://example.org/signed-review')

    def hypothetical_authorize(self,level='PUBLIC_RELEASE',polarity='PROOF'):
        self.new('auth','authorization','owner',level=level,revision=self.c['revision'],destination=self.c['destination'],scope='SOURCE',polarity=polarity)

    def test_actual_false_source_with_valid_replayed_model(self):
        r=self.result();self.assertEqual([r[k] for k in AXES],
             ['REFUTED','MODEL_PROOF_VERIFIED','MISMATCH','UNASSESSED','MODEL_PROOF_REPRODUCED','PENDING','NOT_GRANTED'])
        self.assertFalse(r['source_result_formally_verified']);self.assertFalse(r['qualified_public_release_eligible'])

    def test_forged_promotion_fails(self):
        self.c['asserted']={'source_result_formally_verified':True}
        with self.assertRaisesRegex(ValueError,'Unsupported progression'):self.result()

    def test_status_injected_outside_derived_fields_fails(self):
        self.c['formal_verification']='SOURCE_PROOF_VERIFIED'
        with self.assertRaisesRegex(ValueError,'top-level'):self.result()

    def test_unpinned_ledger_fails(self):
        with self.assertRaisesRegex(ValueError,'digest'):evaluate(ROOT/'example-claims.json',ROOT/'evidence-ledger.json','0'*64)

    def test_claim_transplant_fails(self):
        self.c['proposition']+=' even for all other primes'
        with self.assertRaisesRegex(ValueError,'mismatch'):self.result()

    def test_mutated_proof_file_fails_hash(self):
        with self.files['lean'].open('a') as f:f.write('-- altered\n')
        with self.assertRaisesRegex(ValueError,'digest'):evidence_paths(self.root,self.l)

    def test_forbidden_axiom_fails(self):
        p=self.files['named_replay'];p.write_text(p.read_text().replace('Quot.sound','sorryAx'))
        with self.assertRaisesRegex(ValueError,'axioms'):self.result()

    def test_no_kernel_replay_fails(self):
        p=self.files['named_replay'];p.write_text(p.read_text().replace('replaying BlindUnivariate',''))
        with self.assertRaisesRegex(ValueError,'kernel replay'):self.result()

    def test_wrong_declaration_fails(self):
        self.events['model-proof']['declaration']='Other.fake'
        with self.assertRaisesRegex(ValueError,'source theorem'):self.result()

    def test_missing_source_hash_in_replay_fails(self):
        p=self.files['named_replay'];p.write_text(p.read_text().replace(sha(self.files['lean'].read_bytes()),'0'*64))
        with self.assertRaisesRegex(ValueError,'source bytes'):self.result()

    def test_same_actor_under_alias_cannot_count_as_independent(self):
        self.l['actors']['operator']['principal']=self.l['actors']['curator']['principal']
        with self.assertRaisesRegex(ValueError,'separately identified'):self.result()

    def test_same_build_identifier_cannot_count_as_independent(self):
        self.events['independent-model-replay']['run_id']=self.events['model-proof']['run_id']
        with self.assertRaisesRegex(ValueError,'separately identified'):self.result()

    def test_reproduction_from_other_sha_rejected(self):
        self.events['independent-model-replay']['source_sha256']='0'*64
        with self.assertRaisesRegex(ValueError,'different source'):self.result()

    def test_algorithmic_reviewer_is_not_human(self):
        self.hypothetical_review();self.l['actors']['person']['kind']='bot'
        with self.assertRaisesRegex(ValueError,'named human'):self.result()

    def test_undocumented_person_cannot_pass_human_gate(self):
        self.hypothetical_review();self.l['actors']['person']['identity_evidence']=''
        with self.assertRaisesRegex(ValueError,'named human'):self.result()

    def test_prior_result_and_no_human_review_still_allow_formal_proof(self):
        self.hypothetical_source();r=self.result()
        self.assertTrue(r['source_result_formally_verified']);self.assertEqual(r['historical_originality'],'PRIOR_RESULT')
        self.assertEqual(r['human_mathematical_review'],'PENDING');self.assertFalse(r['qualified_public_release_eligible'])

    def test_refutation_is_not_proof_of_the_assertion(self):
        self.hypothetical_source('REFUTATION');r=self.result()
        self.assertTrue(r['source_result_formally_verified']);self.assertEqual(r['formal_verification'],'SOURCE_REFUTATION_VERIFIED')
        self.assertEqual(r['mathematical_validity'],'REFUTED')

    def test_false_source_positive_formal_receipt_contradiction(self):
        self.events['model-proof']['scope']='SOURCE'
        with self.assertRaisesRegex(ValueError,'contradicts'):self.result()

    def test_draft_only_does_not_authorize_qualified_publication(self):
        self.hypothetical_source();self.hypothetical_review();self.hypothetical_authorize('DRAFT_ONLY')
        self.assertFalse(self.result()['qualified_public_release_eligible'])

    def test_authorization_wrong_venue_or_revision_rejected(self):
        self.hypothetical_authorize();self.events['auth']['destination']='another repository'
        with self.assertRaisesRegex(ValueError,'venue or revision'):self.result()

    def test_model_authorization_does_not_cover_source_publication(self):
        self.hypothetical_source();self.hypothetical_review();self.hypothetical_authorize()
        self.events['auth']['scope']='MODEL';self.assertFalse(self.result()['qualified_public_release_eligible'])

    def test_trusted_role_cannot_impersonate_designated_owner(self):
        self.hypothetical_authorize();self.l['actors']['operator']['roles'].append('owner');self.events['auth']['actor']='operator'
        with self.assertRaisesRegex(ValueError,'designated owner'):self.result()

    def test_wrong_polarity_blocks_release(self):
        self.hypothetical_source('REFUTATION');self.hypothetical_review('PROOF');self.hypothetical_authorize(polarity='REFUTATION')
        self.assertFalse(self.result()['qualified_public_release_eligible'])

    def test_search_absence_never_proves_firstness(self):
        self.hypothetical_source();self.events['prior']['finding']='WORLD_FIRST'
        with self.assertRaisesRegex(ValueError,'historical evidence'):self.result()

    def test_publication_status_does_not_create_math_validity(self):
        self.hypothetical_authorize();r=self.result();self.assertEqual(r['publication_authorization'],'PUBLIC_RELEASE')
        self.assertEqual(r['mathematical_validity'],'REFUTED');self.assertFalse(r['qualified_public_release_eligible'])

    def test_hypothetical_known_source_with_all_controls_is_eligible(self):
        self.hypothetical_source();self.hypothetical_review();self.hypothetical_authorize()
        self.assertTrue(self.result()['qualified_public_release_eligible'])

    def test_unassessed_source_cannot_pass_on_an_unrelated_reference(self):
        self.c['receipts']=[];self.assertFalse(self.result()['source_result_formally_verified'])
        self.assertEqual(self.result()['mathematical_validity'],'UNASSESSED')

    def test_ambiguous_duplicate_evidence_fails(self):
        self.events['math2']=copy.deepcopy(self.events['math']);self.c['receipts'].append('math2')
        with self.assertRaisesRegex(ValueError,'reconciled'):self.result()

if __name__ == '__main__':unittest.main()
