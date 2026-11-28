"""Exact-integer checks using the original recurrence and independently computed binomials."""
from math import comb


def series(d,t,maximum):
    a=[1]
    powers=[[1] for _ in range(d+1)]
    for n in range(1,maximum+1):
        a.append(t*powers[d][n-1])
        powers[0].append(0)
        for j in range(1,d+1):
            powers[j].append(sum(a[i]*powers[j-1][n-i] for i in range(n+1)))
    return a


def order(p,n):
    assert n!=0
    result=0
    while n%p==0:
        result+=1
        n//=p
    return result


def digits(p,n):
    result=0
    while n:
        n,r=divmod(n,p)
        result+=r
    return result


count=0
for d in range(2,10):
    for t in (-6,-2,-1,0,1,3,6):
        for n,b in enumerate(series(d,t,45)):
            den=(d-1)*n+1
            top=comb(d*n,n)
            assert den*b==t**n*top
            assert b==t**n*(comb(d*n+1,n)//(d*n+1))
            if t==0:
                assert b==int(n==0)
                continue
            for p in (2,3,5,7,11,13):
                expect=n*order(p,t)+order(p,top)-order(p,den)
                assert order(p,b)==expect
                right=(p-1)*n*order(p,t)+digits(p,n)+digits(p,den)
                for e in (0,expect,expect+1):
                    assert (b%(p**e)==0)==((p-1)*e+digits(p,d*n)+1<=right)
                count+=1
assert series(2,-2,3)[3]==-40 and order(2,-40)==3
assert order(2,comb(6,3))==2 and order(2,4)==2
assert series(2,0,3)==[1,0,0,0]
print("PASS | source recurrence and two binomial formulas for 2,576 coefficients.")
print(f"PASS | {count:,} prime valuations and {3*count:,} prime-power threshold comparisons.")
print("Cancellation witness: d=2, t=-2, n=3 gives -40 of order 3 at p=2; the numerator and denominator both have order 2.")
print("Zero weight gives constant series 1, so positive coefficients have no finite valuation.")
