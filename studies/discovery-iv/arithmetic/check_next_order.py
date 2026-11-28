"""Check both second-order valuations against the original A186997 equation."""
from fractions import Fraction
from math import comb, prod
from cartier_a186997 import source_terms


def v(n):
    if isinstance(n, Fraction):
        return v(n.numerator) - v(n.denominator)
    assert n != 0
    return (abs(n) & -abs(n)).bit_length()-1


def cat(n):
    return comb(2*n,n)//(n+1)


def power_coefficient(m,j):
    numerator = m*comb(2*j+m,j)
    value, remainder = divmod(numerator,2*j+m)
    assert remainder == 0
    return value


def term(h,l,r):
    k=h-l
    j=2*l+r
    return cat(k-1)*2**j*power_coefficient(2*k,j)


def main():
    limit = 320
    a=source_terms(2*limit)
    assert a[:7] == [1,1,4,19,104,614,3816]
    counts=[0,0]
    for h in range(1,limit+1):
        even_lead=cat(h-1)
        even_excess=1 if h==1 else 1+v(h*(h-1))
        assert v(a[2*h-1]+even_lead)-v(even_lead)==even_excess
        odd_lead=4*h*cat(h-1)
        if h==1 or h%2==0:
            odd_excess=1
        elif h==3:
            odd_excess=5
        else:
            odd_excess=3+v(h*h-1)
        assert v(a[2*h]+odd_lead)-v(odd_lead)==odd_excess
        if h>80:
            continue
        for r, lead in enumerate((even_lead,odd_lead)):
            terms=[term(h,l,r) for l in range(h)]
            assert terms[0]==lead
            degree=2*h+r
            assert 2**(degree-1)*cat(degree-1)-sum(terms)==a[degree-1]
            for l in range(1,h):
                relative = v(terms[l])-v(lead)
                if r==0:
                    predicted=(l+sum(v(h-i) for i in range(l+1))-v(l)
                               +v(comb(h+l-1,l-1)))
                else:
                    predicted=l.bit_count()+sum(v(h*h-i*i) for i in range(1,l+1))
                assert relative==predicted, (h,l,r,relative,predicted)
                counts[r]+=1
        if h>=3:
            ratio=Fraction(term(h,1,1)+term(h,2,1),odd_lead)
            formula=Fraction(2*(h*h-1)*(2*h+3)*(2*h**3+5*h*h+2*h-45),
                             15*(2*h-5)*(2*h-3))
            assert ratio==formula
    print(f"Both predicted exact excesses match {2*limit} coefficients of the source quartic.")
    print(f"Two finite term expansions match {2*80} independent coefficients.")
    print(f"Verified {counts[0]} even-degree and {counts[1]} odd-degree individual valuation identities.")
    print("Verified the two-summand exact rational identity at every h from 3 through 80.")
    print("Boundary cases h=1,2,3 and binary carry runs around powers of two are included.")


if __name__=="__main__":
    main()
