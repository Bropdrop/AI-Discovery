"""Independent source-recurrence checks and explicit failed strengthenings."""
from math import comb

def catalan(n):
    return comb(2*n,n)//(n+1)

def valuation(n):
    assert n
    a=abs(n)
    return (a & -a).bit_length()-1

def power_product(f,g,n):
    return sum(f[i]*g[n-i] for i in range(n+1))

def source(nmax):
    a,square,cube,fourth=[1],[1],[1],[1]
    for n in range(1,nmax+1):
        a.append(cube[n-1]+(fourth[n-2] if n>=2 else 0))
        square.append(power_product(a,a,n))
        cube.append(power_product(a,square,n))
        fourth.append(power_product(square,square,n))
    return a

limit=512
a=source(2*limit)
assert a[:7]==[1,1,4,19,104,614,3816]
for h in range(1,limit+1):
    c=catalan(h-1)
    vodd=valuation(c)+(1 if h==1 else 1+valuation(h)+valuation(h-1))
    L=4*h*c
    extra=1 if h==1 or h%2==0 else (5 if h==3 else 3+valuation(h-1)+valuation(h+1))
    veven=valuation(L)+extra
    for z,expected in ((a[2*h-1]+c,vodd),(a[2*h]+L,veven)):
        assert z % (2**(expected+1)) == 2**expected
    if h>=2:
        # The wrong sign loses the extra dyadic information at every tested odd index.
        assert valuation(a[2*h-1]-c)==valuation(c)+1
assert a[1]+1==2
assert a[3]+1==20 and a[3]-1==18
assert a[4]+8==112 and a[4]-8==96
assert a[6]+24==3840 and valuation(3840)-valuation(24)==5
assert a[10]+280==7_581_184 and valuation(a[10]+280)-valuation(280)==6
print("PASS | 1,024 exact dyadic residues from the source recurrence, n=1 through 1024.")
print("For each case the residue mod 2^(V+1) is 2^V, so an extra factor two fails.")
print("Wrong-sign witness: a3+C1=20 has order 2, while a3-C1=18 has order 1.")
print("Small cases: a1+C0=2; a4+8=112; a6+24=3840; a10+280=7581184.")
