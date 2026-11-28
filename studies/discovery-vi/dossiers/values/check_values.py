"""Independent residue-ring checker for the finite signatures and first signed discrepancies."""
from itertools import product
from math import gcd


def signature(p, m):
    return tuple(pow(p[0], j, m) * x % m for j, x in enumerate(p))


def canonical(p, m):
    return tuple(x % (m // gcd(m, pow(p[0], j, m))) for j, x in enumerate(p))


def source_coefficients(p, m, last):
    # s[0]=0. At degree n, evaluate [x^(n-1)]P(s) by Horner and Cauchy products.
    s = [0]
    for n in range(1, last+1):
        height = n-1
        value = [0]*n
        for a in reversed(p):
            value = [(sum(value[i]*s[k-i] for i in range(k+1)) + (a if k == 0 else 0)) % m
                     for k in range(n)]
        s.append(value[height])
    return tuple(s)


def main():
    cases=pairs=invisible=0
    for m in range(1,9):
        signatures, forms, series = {}, {}, {}
        data=[]
        for p in product(range(m), repeat=4):
            sig, form, sol = signature(p,m), canonical(p,m), source_coefficients(p,m,7)
            assert signatures.setdefault(sig, (form,sol)) == (form,sol)
            assert forms.setdefault(form,(sig,sol)) == (sig,sol)
            assert series.setdefault(sol,(sig,form)) == (sig,form)
            assert canonical(form,m) == form
            invisible += (form!=p)
            data.append((sig,sol))
            cases+=1
        for i,(sig,sol) in enumerate(data):
            for stride in (1,7,41,177,523):
                other,t = data[(i+stride)%len(data)]
                mismatch = next((j for j in range(4) if sig[j]!=other[j]), None)
                if mismatch is None:
                    assert sol==t
                else:
                    assert sol[:mismatch+1]==t[:mismatch+1]
                    assert (sol[mismatch+1]-t[mismatch+1])%m == (sig[mismatch]-other[mismatch])%m
                pairs+=1
        print(f'm={m}: {len(data)} drivers, {len(forms)} distinct canonical solutions')
    print(f'PASS {cases} drivers, {pairs} first-discrepancy comparisons, {invisible} noncanonical drivers')

if __name__=='__main__':
    main()
