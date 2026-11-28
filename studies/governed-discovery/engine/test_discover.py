"""Regression checks for source extraction, denominator guards, branch selection and shifts."""
from math import comb
from random import Random
import unittest
from discover import Field, Unsupported, source_equations

class DiscoveryTests(unittest.TestCase):
    def test_guarded_source(self):
        self.assertEqual(list(source_equations("G.f. A(x) satisfies: A(x) = 1+x*A(x)^2.")),
                         ["A(x) = 1+x*A(x)^2"])
        for s in ["Conjecture: A(x) = 1+x*A(x)^2.", "E.g.f. A(x) = 1+x*A(x)^2."]:
            self.assertEqual(list(source_equations(s)),[])

    def test_source_matches(self):
        field=Field(2)
        for source, initial, shift in [("A(x)=1+x*A(x)^3+x^2*A(x)^4",1,0),
                          ("A(x)=x*(4*A(x)^4+4*A(x)^2+1)/(2*A(x)^2-A(x)+1)",0,1),
                          ("(A(x)-1)/A(x)^2=(x-x^2)/(1+x)",1,0)]:
            poly=field.implicit(source,initial)
            self.assertIsNone(field.obstruction(poly,shift))
            self.assertEqual(sum(j*u*initial**(j-1) for (i,j),u in poly.items() if not i and j)%2,1)

    def test_dilations_and_denominators(self):
        self.assertEqual(Field(3).implicit("A(x)=1+x*A(x^9)",1),Field(3).implicit("A(x)=1+x*A(x)^9",1))
        self.assertEqual(Field(2).implicit("A(x)=1+x*A(-x)^2",1),Field(2).implicit("A(x)=1+x*A(x)^2",1))
        for source,p in [("A(x)=(2+2*x)/2",2),("A(x)=1/A(x)",3),("A(x)=A(-x)",3),
                         ("A(x)=__import__('os')",2),("A(x)=A(x^6)",3)]:
            with self.assertRaises(Unsupported):
                Field(p).implicit(source,0)

    def test_ambiguous_root(self):
        p=Field(2).implicit("(A(x)-1)*(1+x*A(x)^2-A(x))=0",1)
        self.assertIsNone(Field(2).obstruction(p,0))
        self.assertEqual(sum(j*v for (i,j),v in p.items() if i==0)%2,0)

    def test_first_obstruction_by_independent_series_arithmetic(self):
        rng=Random(168505)
        width=66
        for p in (2,3,5):
            for shift in (0,1):
                a=[0]*width
                idx=0
                while shift+idx<width:
                    a[shift+idx]=1
                    idx=1+p*idx
                powers=[[1]+[0]*(width-1)]
                for _ in range(5):
                    prior=powers[-1]
                    powers.append([sum(a[i]*prior[n-i] for i in range(n+1))%p for n in range(width)])
                for _ in range(25):
                    poly={(i,j):rng.randrange(1,p) for i in range(3) for j in range(6) if rng.randrange(2)}
                    actual=[sum(v*powers[j][n-i] for (i,j),v in poly.items() if i<=n)%p for n in range(width)]
                    first=next(((n,c) for n,c in enumerate(actual) if c),None)
                    self.assertEqual(Field(p).obstruction(poly,shift),first)
if __name__=="__main__":
    unittest.main()
