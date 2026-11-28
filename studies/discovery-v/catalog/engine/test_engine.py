"""Property tests compare the eliminant with independently expanded coefficients."""
import json
import math
from pathlib import Path
import random
import unittest

from discover import scan, split_equation
from generate_lean import declaration, render, SAMPLE
from polymaps import Unsupported, discrepancy, normalize, target

ROOT=Path(__file__).resolve().parent.parent

def direct(rows,m,n):
    def multiply(a,b):
        return [sum(a[j]*b[k-j] for j in range(k+1))%m for k in range(n+1)]
    x=[0]*(n+1)
    for k in range(1,n+1):
        powers=[[1]+[0]*n]
        for _ in range(max(map(len,rows))-1): powers.append(multiply(powers[-1],x))
        x[k]=sum(c*powers[j][k-i-1] for i,row in enumerate(rows[:k]) for j,c in enumerate(row))%m
    return x

class DiscoveryTests(unittest.TestCase):
    def test_cubic_before_mod_three(self):
        f,h=normalize('A(x)^3=1+x*(A(x)+A(x)^2+A(x)^9)',1)
        self.assertEqual(h,[3,3,1])
        self.assertEqual(f,[[1,3,9,18,21,15,6,1]])
        self.assertEqual(discrepancy(f,target(7,'shifted',3),3),(None,[]))

    def test_bivariate_witness(self):
        f,_=normalize('A(x)=1+x*A(x)^2+x^2*(A(x)^2-A(x))',1)
        self.assertEqual(discrepancy(f,target(2,'fuss',4),4),((3,1),[0,0,1,1]))

    def test_bivariate_cancellation(self):
        f,_=normalize('A(x)=1+x*A(x)^3+x^2*A(x)^4',1)
        self.assertEqual(discrepancy(f,target(2,'fuss',2),2),(None,[]))
        self.assertIsNotNone(discrepancy(f,target(2,'fuss',4),4)[0])

    def test_fail_closed(self):
        for eq in ['A(x)=1+x/(A(x)-1)','A(x)=1+x/(1+A(x))',
                   'A(x)=1+x*A(x)^99','A(x)=1+x*__import__("sys")',
                   'A(x)^2=3+x*A(x)','(A(x)-1)^2=x*A(x)']:
            with self.subTest(eq=eq), self.assertRaises(Unsupported): normalize(eq,1)
        with self.assertRaises(Unsupported): split_equation('E.g.f. A(x)=1+x*A(x)^2')

    def test_known_first_difference_including_zero_divisors(self):
        for m in (2,3,4,5,6,8,9):
            model=target(2,'fuss',m)
            for j in range(9):
                for c in range(1,m):
                    f=model+[0]*max(0,j+1-len(model));f[j]+=c
                    self.assertEqual(discrepancy([f],model,m)[0],(j+1,c))

    def test_random_fixed_points_independent_expansion(self):
        rng=random.Random(926549)
        for _ in range(90):
            m=rng.choice([2,3,4,6,8,9])
            rows=[[rng.randint(-6,7) for _ in range(rng.randint(1,4))]
                  for _ in range(rng.randint(1,4))]
            model=[1]+[rng.randint(-5,5) for _ in range(rng.randint(1,4))]
            predicted,_=discrepancy(rows,model,m)
            n=max(6, predicted[0] if predicted else 11)
            u=direct(rows,m,n); t=direct([model],m,n)
            first=next(((i,(a-b)%m) for i,(a,b) in enumerate(zip(u,t)) if a!=b),None)
            self.assertEqual(first,predicted)

    def test_fuss_expansion_and_survivors(self):
        f,_=normalize('A(x)^3=1+x*(A(x)+A(x)^2+A(x)^9)',1)
        u=direct(f,3,44)
        for n in range(1,len(u)):
            k=(n-1)//7
            expected=math.comb(7*k,k)//(6*k+1) if n%7==1 else 0
            self.assertEqual(u[n],expected%3)
        self.assertEqual((u[29],u[36]),(0,2))

    def test_golden_sample(self):
        sample=ROOT/'sample'
        s,l=scan(sample/'catalog.json', sample/'seq')
        self.assertEqual(s,json.loads((sample/'expected/summary.json').read_text()))
        self.assertEqual(l,json.loads((sample/'expected/ledger.json').read_text()))
        self.assertEqual(s['preselected_lines'],s['accepted_lines']+sum(s['rejected_lines'].values()))
        self.assertEqual(render(l,SAMPLE),(ROOT/'lean/GeneratedPolynomialCertificates.lean').read_text())

    def test_generator_rejects_forged_margin(self):
        with self.assertRaises(ValueError): declaration('A000000',[[1,3]],'fuss',2,4,[10,1])

if __name__=='__main__': unittest.main()
