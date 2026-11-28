"""Compare the triangular recurrence, the Lagrange finite sums and the sharp residues."""
from math import comb,gcd
from pathlib import Path
PARAMETERS={'A368633':6,'A368634':4,'A368635':10,'A369083':3}
def catalan(n):return comb(2*n,n)//(n+1)

def coefficients(b,last):
    a=[1]
    for index in range(1,last+1):
        k=index-1
        if k%2==0:
            c=sum(a[j]*a[k-j] for j in range(k+1))
        else:
            c=b*sum(a[j]*a[k-j] for j in range(0,k+1,2))
        a.append(c)
    return a

def lagrange(b,n):
    if n==0:return 1
    if n%2:
        k=(n-1)//2
        numerator=sum(comb(2*k-j,k-j)*comb(2*k+1+j,j)*b**j for j in range(k+1))
        q,r=divmod(numerator,k+1)
    else:
        k=n//2
        numerator=b*sum(comb(2*k-j-2,k-j-1)*comb(2*k+1+j,j)*b**j for j in range(k))
        q,r=divmod(numerator,k)
    assert not r
    return q

def prediction(b,n):
    if n<=1:return 1
    if n%2==0:return b*catalan(n//2-1)
    k=(n-1)//2
    return catalan(k)+b*comb(2*k,k)

def check():
    checked=0
    for b in range(-12,13):
        a=coefficients(b,81)
        for n,v in enumerate(a):
            assert lagrange(b,n)==v,(b,n,'Lagrange')
        error=[abs(value-prediction(b,n)) for n,value in enumerate(a)]
        assert gcd(*error)==b*b
        assert (a[4]-prediction(b,4),a[5]-prediction(b,5))==(3*b*b,7*b*b)
        checked+=len(a)
    print(f'{checked} independent finite-sum evaluations across parameters −12 through 12 and degrees 0 through 81.')
    p=Path(__file__).resolve().parent/'sources'
    for sid,b in sorted(PARAMETERS.items()):
        records=(p/(sid+'.seq')).read_text().splitlines()
        terms=[int(w) for l in records if l.startswith(('%S ','%T ','%U ')) for w in l[11:].split(',') if w]
        assert terms==coefficients(b,len(terms)-1)
        print(f'{sid}: archived coefficients through degree {len(terms)-1} agree, optimal modulus {b*b}.')
if __name__=='__main__':check()
