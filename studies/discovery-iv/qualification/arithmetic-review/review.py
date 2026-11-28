"""Independent checks using a positive Lagrange sum for the source coefficients."""
import argparse
from fractions import Fraction
import json
from math import comb, gcd
from pathlib import Path


def coefficient(n):
    # Set t=xA^2. Then A=(1+t^2)/(1-t) and t=x*((1+t^2)/(1-t))^2.
    # Lagrange gives (2n+1)a_n = [t^n]((1+t^2)/(1-t))^(2n+1).
    term = comb(3*n, n)
    total = term
    for j in range(n//2):
        z = n-2*j
        num = term*(2*n+1-j)*z*(z-1)
        den = (j+1)*(3*n-2*j)*(3*n-2*j-1)
        term, leftover = divmod(num, den)
        assert not leftover
        total += term
    result, leftover = divmod(total, 2*n+1)
    assert not leftover
    return result


def valuation(x):
    assert x
    return (x & -x).bit_length()-1


def output(rows, p, n):
    state = 0
    while n:
        n, d = divmod(n, p)
        state = rows[state][1][d]
    return rows[state][0]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate', type=Path)
    args = parser.parse_args()
    cert = json.loads(args.certificate.read_text())
    assert [(c['prime'],c['exponent']) for c in cert] == [(3,1),(3,2),(5,1),(7,1),(11,1),(13,1)]
    assert [coefficient(j) for j in range(7)] == [1,1,4,19,104,614,3816]
    cutoffs = set(range(1,513)) | {2**h+j for h in range(9,13) for j in (-1,0,1)}
    nchecks = 0
    for h in sorted(cutoffs):
        cat = comb(2*(h-1),h-1)//h
        for r in (0,1):
            n = 2*h+r-1
            a = coefficient(n)
            lead = (4*h if r else 1)*cat
            excess = valuation(a+lead)-valuation(lead)
            if not r:
                target = 1 if h==1 else 1+valuation(h*(h-1))
            elif h==1 or h%2==0:
                target = 1
            elif h==3:
                target = 5
            else:
                target = 3+valuation(h*h-1)
            assert excess==target, (n,r,excess,target)
            for rec in cert:
                p,e=rec['prime'],rec['exponent']
                assert output(rec['rows'],p,n)==a%p**e, (p,e,n)
            nchecks += 1
    for rec in cert:
        p,e=rec['prime'],rec['exponent']
        q=p**e
        labels=rec['gcd_labels']
        weights=list(map(Fraction,rec['rows'][0][2]))
        densities={z:weights[labels.index(g)]/sum(gcd(t,q)==g for t in range(q))
                   if (g:=gcd(z,q)) in labels else Fraction(0) for z in range(q)}
        assert sum(densities.values())==1
        print('q',q,'natural densities implied by the audited certificate, residues 0 through q-1:',
              ' '.join(str(densities[i]) for i in range(q)))
    print('PASS exact source values and both correction formulas at',nchecks,'indices, high index',2*max(cutoffs))
    print('PASS Cartier outputs agree with the independent positive source formula in',len(cert)*nchecks,'checks')

if __name__=='__main__':
    main()
