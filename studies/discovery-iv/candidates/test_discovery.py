import json
from pathlib import Path
import unittest
from check_candidates import geometric_centers, kurkov, luschny, sqrt_minus_two, vp

class CandidateTests(unittest.TestCase):
    def test_zero_and_width_one(self):
        self.assertEqual(list(geometric_centers(0,7)),[1]*8)
        self.assertEqual(list(geometric_centers(15,2)),[1,1,16])
        self.assertEqual(luschny(0),1)

    def test_nondyadic_falsifier(self):
        self.assertEqual(list(geometric_centers(6,2))[-1],7)
        self.assertNotEqual(vp(7,2),(6).bit_count())

    def test_precision_exhaustion(self):
        self.assertEqual(list(kurkov(5)),[1,1,1,2,8,56])
        self.assertEqual(list(kurkov(5,3)),[1,1,1,2,0,0])
        with self.assertRaises(ValueError):
            vp(0,2)

    def test_split_prime_and_tied_cancellation(self):
        alpha,mod=sqrt_minus_two(3,300)
        self.assertEqual((alpha**2+2)%mod,0)
        a=b=0;exists=False;u,v=1,0
        for n in range(1,301):
            u,v=u-2*n*v,v+n*u
            a+=vp((1+n*alpha)%mod,3);b+=vp((1-n*alpha)%mod,3)
            if a==b and vp(v,3)>a:exists=True
        self.assertTrue(exists)

    def test_reports_agree_with_frozen_sources(self):
        root=Path(__file__).resolve().parent
        d=json.loads((root/'verification/screen.json').read_text())
        matches={r['id']:r for r in d['matched']}
        for ident in d['reviewed_ids']:
            src=(root/'sources'/(ident+'.seq')).read_text().splitlines()
            self.assertIn('%N '+ident+' '+matches[ident]['definition'],src)
            self.assertTrue(any(line.startswith('%O '+ident+' '+str(matches[ident]['offset'])+',') for line in src))

if __name__=='__main__':unittest.main()
