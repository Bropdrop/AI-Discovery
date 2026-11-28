from pathlib import Path
import tempfile
import unittest
from run_blind import GRID, prediction_rows, verify_sources

SID='A000001'
HASH='f'*64
INPUTS={'seq/A000/A000001.seq':HASH}
def form(first,field='%N',qualified=False):
    return {'evidence':[{'field':field,'qualified_wording':qualified}],
            'models':[[k,d,m,first] for k,d,m in GRID]}

class BlindAdapterTests(unittest.TestCase):
    def render(self,forms):
        rows=[{'id':SID,'forms':forms,'sha256':HASH}] if forms else []
        return prediction_rows([SID],rows,INPUTS)[0]

    def test_exact_engine_hashes(self):
        verify_sources()

    def test_outside_grammar_is_abstention(self):
        row=self.render([])
        self.assertEqual(row['source_scope'],'none')
        self.assertEqual(len(row['grid']),72)
        self.assertTrue(all(r[-2:] == ['abstain',None] for r in row['grid']))

    def test_counterexample_preserves_orientation_and_degree(self):
        row=self.render([form([3,2],'%F')])
        self.assertEqual(row['source_scope'],'formula')
        self.assertTrue(all(r[-2:]==['different',[3,2]] for r in row['grid']))

    def test_conjectural_remains_conditional(self):
        self.assertEqual(self.render([form(None,'%F',True)])['source_scope'],'qualified')

    def test_disagreement_including_different_witnesses(self):
        for a,b in [(None,[1,1]),([1,1],[2,1]),([1,1],[1,2])]:
            with self.subTest(a=a,b=b):
                self.assertTrue(all(r[-2:]==['ambiguous',None] for r in self.render([form(a),form(b)])['grid']))

    def test_missing_grid_is_detected(self):
        f=form(None);f['models'].pop()
        with self.assertRaises(ValueError): self.render([f])

if __name__=='__main__':unittest.main()
