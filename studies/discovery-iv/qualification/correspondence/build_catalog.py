"""Join independent manual source review, anonymous snapshots, Lean exports and the unchanged registry."""
from pathlib import Path
from collections import Counter, defaultdict
import hashlib,json,re
from correspondence import notes
from module_scope import module_scope

here=Path(__file__).resolve().parent
repo=here/'public-base'; study=repo/'studies/governed-discovery'; evidence=here/'evidence'
SHA='1cf8996189c52b94b5189ebdd9c1d3f8ab76ea0d'
BASE='https://github.com/Bropdrop/AI-Discovery/blob/'+SHA+'/'
OEIS='https://github.com/oeis/oeisdata/blob/091a90f51479669655f4e46343867ea2abd5d4ff/seq/'
load=lambda p:json.loads(p.read_text())
def save(p,d):p.write_text(json.dumps(d,ensure_ascii=False,indent=2)+'\n')
baseline=load(repo/'registry/claims.json')
claims={r['id']:r for r in baseline['claims']}
assert set(claims)==set(notes)
prs=load(evidence/'platform-paths.json')
transcript=(study/'verification/iii/full-replay.txt').read_text()
reviewlog=(repo/'reviews/v0.1.0-rc.1/public-checkout-replay.txt').read_text()
def audited(text):
 return {(m,n):[a.strip() for a in ax.split(',') if a.strip()] for m,n,ax in re.findall(r'^(\w+) \| (\S+) \| #\[(.*?)\]$',text,re.M)}
initial=audited(transcript);review=audited(reviewlog);assert initial==review
assert 'PASS | 61 modules independently replayed' in transcript and 'PASS | 61 modules independently replayed' in reviewlog
fresh_replay=(evidence/'local-replay.log').read_text()
assert fresh_replay.rstrip().endswith('PASS 61 modules')
assert set(re.findall(r'^replaying (\w+)$',fresh_replay,re.M))=={m for m,n in initial}
raw=[json.loads(line) for line in (evidence/'kernel-types.jsonl').read_text().splitlines()]
assert len(raw)==len(initial) and {(r['module'],r['name']) for r in raw}==set(initial)
for r in raw:assert set(initial[r['module'],r['name']])==set(r['axioms'])<={'propext','Classical.choice','Quot.sound'}
byname={t['name']:t for t in raw}
anchors=defaultdict(list)
for c in claims.values():
 for sel in c['lean']:anchors[sel['name']].append(c['id'])
depclaims=defaultdict(set)
for key,c in claims.items():
 todo=[x['name'] for x in c['lean']];seen=set()
 while todo:
  here_name=todo.pop()
  if here_name in seen:continue
  seen.add(here_name);depclaims[here_name].add(key)
  cur=byname.get(here_name)
  if cur:todo.extend(d for d in cur['direct_project_dependencies'] if d in byname)
# Scan declaration start lines; the elaborated type remains the authoritative proposition.
source_decls={}
file_md={}
syntax=re.compile(r'^(?:@\[.*?\]\s*)?(?:(?:private|noncomputable|protected|unsafe|opaque|local|partial)\s+)*(theorem|lemma|def|class|structure|abbrev|inductive|instance)\s+([\w.\'₂₃]+)')
def code_lines(text):
 depth=0
 for raw_line in text.splitlines():
  line=[];pos=0
  while pos<len(raw_line):
   marker=raw_line[pos:pos+2]
   if marker=='/-': depth+=1;pos+=2;continue
   if depth and marker=='-/':depth-=1;pos+=2;continue
   if not depth and marker=='--':break
   if not depth:line.append(raw_line[pos])
   pos+=1
  yield ''.join(line)
for f in sorted((study/'lean').glob('*.lean')):
 lines=code_lines(f.read_text())
 ns=[];cmds={}
 for line,s in enumerate(lines,1):
  if m:=re.match(r'^namespace ([\w.]+)',s):ns.append(m[1])
  if m:=re.match(r'^end ([\w.]+)',s):
   if ns and ns[-1]==m[1]:ns.pop()
  if m:=syntax.match(s):
   name='.'.join([*ns,m[2]])
   cmds[name]={'source_name':name,'line':line,'kind':m[1],'private':'private ' in s[:m.start(1)]}
 source_decls[f.stem]=cmds
 file_md[f.stem]=dict(source=BASE+str(f.relative_to(repo)),sha256=hashlib.sha256(f.read_bytes()).hexdigest())
def source_match(m,n):
 clean=re.sub(r'^_private\.[^.]+\.\d+\.','',n);cmds=source_decls[m]
 if clean in cmds:return cmds[clean],True
 pref=[s for k,s in cmds.items() if clean.startswith(k+'.')]
 if pref:return max(pref,key=lambda c:len(c['source_name'])),False
 return None,False
coverage=[];unlocated=[]
for r in sorted(raw,key=lambda r:(r['module'],r['name'])):
 m=r['module'];n=r['name'];s,exact=source_match(m,n)
 anchor_module=m
 if not s:
  clean=re.sub(r'^_private\.[^.]+\.\d+\.','',n)
  alternatives=[(mod,c) for mod,cmd in source_decls.items() for k,c in cmd.items() if clean.startswith(k+'.')]
  if alternatives:anchor_module,s=max(alternatives,key=lambda a:len(a[1]['source_name']))
 if not s:unlocated.append((m,n))
 direct=exact and s['kind'] in ('theorem','lemma')
 role=('REGISTERED_TARGET_OR_SUPPORT' if n in anchors else 'AUTHORED_PRIVATE_HELPER' if direct and s['private'] else 'AUTHORED_PUBLIC_THEOREM' if direct else 'GENERATED_AUXILIARY')
 rec=dict(module=m,name=n,role=role,source_url=file_md[anchor_module]['source']+('#L'+str(s['line']) if s else ''),source_anchor_kind=('AUTHORED' if direct else 'GENERATED_FROM_NATIVE_COMMAND' if s and anchor_module==m else 'GENERATED_FOR_IMPORTED_PROJECT_COMMAND' if s else 'GENERATED_IN_MODULE_NO_AUTHORED_PARENT_LINE'),module_scope=module_scope[m],source_parent=s['source_name'] if s else None,declared_at_line=s['line'] if s else None,source_command=s['kind'] if s else None,registered_claims=anchors[n],through_theorem_dependencies=sorted(depclaims[n]),proposition=r['type'],transitive_axioms=sorted(r['axioms']),direct_project_references=sorted(r['direct_project_dependencies']))
 coverage.append(rec)
with (here/'theorem-map.jsonl').open('w') as fh:
 for d in coverage:fh.write(json.dumps(d,ensure_ascii=False)+'\n')
topical={}
for m in file_md:
 rows=[r for r in coverage if r['module']==m]
 topical[m]=dict(scope_and_limit=module_scope[m],**file_md[m],roles=dict(Counter(r['role'] for r in rows)),named_targets=sorted({i for r in rows for i in r['registered_claims']}),indirect_registered_targets=sorted({i for r in rows for i in r['through_theorem_dependencies']}))
assert set(module_scope)==set(file_md)
assert { (m,s['line']) for m,cs in source_decls.items() for s in cs.values() if s['kind'] in ['theorem','lemma'] }=={ (d['module'],d['declared_at_line']) for d in coverage if d['role']!='GENERATED_AUXILIARY' }
save(here/'module-map.json',topical)
source_ids={s['id'] for s in load(evidence/'sources.json')['files']}
def oeis_evidence(subject):
 lines=(evidence/'oeis'/(subject+'.seq')).read_text().splitlines()
 pat={'A402459':'n = 3 up to','A186997':'2-adic valuation of a','A397588':'Conjecture: a(n) is odd','A267515':'62','A131935':'Conjectures from','A389536':'Conjecture: for n > 1','A085357':'Characteristic function of Fibbinary','A003714':'adjacent 1','A268300':'Conjecture:','A268301':'Conjecture:','A368633':'Conjecture','A368634':'Conjecture','A368635':'Conjecture','A222013':'Conjecture:','A222014':'Conjecture:'}.get(subject)
 hits=[i for i,l in enumerate(lines,1) if l.startswith(('%N ','%O ')) or (pat and pat.lower() in l.lower())]
 url=OEIS+subject[:4]+'/'+subject+'.seq'
 return [url+'#L'+str(n) for n in hits]
significant={
 'prior.A131935': ('EXTERNAL_OTHER_PROOF_SUBMITTED','EXTERNAL_OTHER_PROOF_MERGED',12912),
 'prior.A389536':('EXTERNAL_OTHER_PROOF_SUBMITTED','EXTERNAL_OTHER_PROOF_NOT_MERGED_AT_CHECK',16985),
 'prior.A267515':('EXTERNAL_OTHER_PROOF_SUBMITTED','EXTERNAL_OTHER_PROOF_NOT_MERGED_AT_CHECK',13101),
 'A397588.parity':('EXTERNAL_OTHER_PROOF_SUBMITTED','EXTERNAL_OTHER_PROOF_NOT_MERGED_AT_CHECK',13790),
 'A368635.parity':('OWNER_PLATFORM_PROOF_SUBMITTED','OWNER_PROOF_NOT_MERGED_AT_CHECK',15924),
}
record=[]
for i,r in claims.items():
 cls,hyp,challenge,bridge=notes[i];old=r['validity'];names=[n['name'] for n in r['lean']]
 ext,accept,nr=significant.get(i,('UNKNOWN','UNKNOWN',0))
 pub=[x for x in prs if x['number']==nr]
 ident=(('Owner Bropdrop’s separately submitted platform file; registry module is a related proof presentation.' if nr==15924 else 'Another author’s proof path concerning this OEIS ID. This evidence does not transfer authorship or approval to the registry artifact.') if nr else 'No matching proof submission for this exact registry assertion and artifact was established by the recorded scoped search. The project’s public review branch alone is not an external disposition.')
 hist=r['originality']
 hist_grade={'KNOWN':'PRIOR_RESULT_DOCUMENTED','INDEPENDENTLY_REDISCOVERED':'PRIOR_RESULT_OR_IMPLICATION_DOCUMENTED','NEW_FORMALIZATION':'FORMAL_ARTIFACT_PRESENT_PRIORITY_UNDETERMINED','POTENTIALLY_ORIGINAL':'TARGETED_SEARCH_ONLY_PRIORITY_UNDETERMINED','OPEN':'SOURCE_CONJECTURE_UNRESOLVED'}[hist]
 if i in {'core.frobenius-support','core.digit-inverse'}:
  hist_grade='CLASSICAL_COMPONENT_DOCUMENTED_PRIORITY_OF_FULL_GROUP_UNDETERMINED'
 overlay=dict(mathematical_validity={'FORMALLY_PROVED':'SUPPORTED_WITH_LISTED_SCOPE','DISPROVED':'REFUTED_WITHIN_STATED_MODEL','OPEN':'OPEN'}[old],formal_verification='EXACT_LISTED_DECLARATIONS_KERNEL_CHECKED' if names else 'NO_FULL_DECLARATION',independent_reproduction='FRESH_SOURCE_BUILD_AND_INDEPENDENT_61_MODULE_KERNEL_REPLAY' if names else 'NOT_APPLICABLE_TO_UNRESOLVED_PROPOSITION',historical_originality=hist_grade,external_submission=ext,official_acceptance=accept)
 named_sources=[url for x in r['subjects'] if x in source_ids for url in oeis_evidence(x)]
 record.append(dict(id=i,original_claim=r['claim'],original_scope=r['scope'],original_status=dict(validity=old,originality=hist),six_axis_overlay=overlay,correspondence=cls,source_bridge=bridge,necessary_hypotheses_and_nonvacuity=hyp,adversarial_alternative=challenge,credit=r['attribution'],sources=list(dict.fromkeys(named_sources+r['public_sources'])),lean=[dict(name=n,url=next(d['source_url'] for d in coverage if d['name']==n)) for n in names],platform_scope=ident,platform_evidence=[p['url'] for p in pub]))
save(here/'claim-overlay.json',dict(baseline_sha=SHA,axes=['mathematical_validity','formal_verification','independent_reproduction','historical_originality','external_submission','official_acceptance'],claims=record))
summary=dict(commit=SHA,claims=len(claims),modules=len(file_md),total_theorem_constants=len(coverage),source_declarations=sum(1 for r in coverage if r['role']!='GENERATED_AUXILIARY'),roles=dict(Counter(r['role'] for r in coverage)),unlocated_source_parents=unlocated)
save(here/'coverage-summary.json',summary);print(summary)
