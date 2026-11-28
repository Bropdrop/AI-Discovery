"""Check P(x,S)=0 using denominator clearing over a prime field.

Input {(i,j):c} represents sum c*x**i*y**j. Output lists are in ascending degree.
"""
from math import comb
from random import Random
from crosscheck import indices, power


def obstruction(poly, p):
    if not poly:
        return []
    d = max(i for i, j in poly)
    result = [0] * (1 + max(p*(d-i)+i+j for i,j in poly))
    for (i,j), c in poly.items():
        for k in range(i+1):
            r=p*(d-i)+j+k
            result[r]=(result[r]+c*comb(i,k)*(-1)**(i-k)) % p
    while result and not result[-1]:
        result.pop()
    return result


def check():
    rng=Random(368634)
    for p in [2,3,5,7]:
        model={(1,p):1,(0,1):-1,(0,0):1}
        assert not obstruction(model,p)
        # The standard solution is also a root of (Y-1)*model, but so is Y=1.
        product={(1,p+1):1,(1,p):-1,(0,2):-1,(0,1):2,(0,0):-1}
        assert not obstruction(product,p) and obstruction({(0,1):1,(0,0):-1},p)
        for _ in range(80):
            poly={(i,j):rng.randrange(p) for i in range(4) for j in range(6)}
            test=obstruction(poly,p)
            # A nonzero certificate provides a finite witness at order at most its degree.
            width=40
            S=[int(i in indices(p,width)) for i in range(width)]
            powers=[power(S,j,width,p) for j in range(6)]
            actual=[sum(c*powers[j][n-i] for (i,j),c in poly.items() if n>=i)%p
                    for n in range(width)]
            assert bool(test) == any(actual)
            if test:
                # ord_1(N) agrees with the first nonzero coefficient of P(x,S).
                valuation=next(k for k in range(len(test)) if
                    sum(c*comb(j,k) for j,c in enumerate(test) if j>=k)%p)
                assert valuation == next(n for n,x in enumerate(actual) if x)
    print("320 bivariate test polynomials: all vanishing and first-witness predictions matched.")
    print("Counterexample to automatic branch selection: 1 and S both solve (Y-1)(xY^p-Y+1)=0.")


if __name__=="__main__":
    check()
