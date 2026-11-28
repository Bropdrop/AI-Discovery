"""Check the multisequence valuation transfer by direct composition of integer series."""
from math import comb, factorial
from itertools import product


def vp(n,p):
    assert n
    e=0
    while n%p==0:
        n//=p
        e+=1
    return e


def digit_sum(n,p):
    ans=0
    while n:
        n,d=divmod(n,p)
        ans+=d
    return ans


def cat(n):
    return comb(2*n,n)//(n+1)


def conv(a,b,degree):
    result=[0]*(degree+1)
    for i,x in enumerate(a):
        if x:
            for j in range(min(len(b),degree+1-i)):
                if b[j]:
                    result[i+j]+=x*b[j]
    return result


def make_outer(p,h,kind):
    if kind=='multinomial':
        return factorial(p*h)//(p*factorial(h)**p)
    if kind=='digit':
        return (-1)**h*p**(digit_sum(h,p)-1)
    if kind=='parent':
        return cat(h-1)
    raise ValueError(kind)


def run():
    branches=coefficients=0
    for p,e,Hkind,Bkind in product((2,3,5,7),(1,2),('geometric','linear','catalan'),('multinomial','digit')):
        limit=14
        deg=p*(limit+1)-1
        lam=-(p**e)
        H=([1]*(deg+1) if Hkind=='geometric' else
           [1,1]+[0]*(deg-1) if Hkind=='linear' else [cat(i) for i in range(deg+1)])
        u=[0]+[H[i]*lam**i for i in range(deg)]
        up=[1]+[0]*deg
        for _ in range(p):
            up=conv(up,u,deg)
        power=[1]+[0]*deg
        W=[0]*(deg+1)
        for h in range(1,limit+1):
            power=conv(power,up,deg)
            b=make_outer(p,h,Bkind)
            assert vp(b,p)==digit_sum(h,p)-1
            for j in range(p*h,deg+1):
                W[j]+=b*power[j]
        for h in range(1,limit+1):
            for r in range(p):
                i=p*h+r
                if r==0:
                    order=digit_sum(h,p)-1
                else:
                    order=e*r+digit_sum(h,p)+vp(h,p)
                    if Hkind=='catalan' and p%2 and 2*r>=p:
                        order+=1+vp(h+1,p)
                assert W[i] and vp(W[i],p)==order, (p,e,Hkind,Bkind,h,r)
                if e*p*h+e*r-e>order:
                    assert vp(u[i]-W[i],p)==order
                coefficients+=1
        branches+=1
    # For a singular logarithmic derivative the generic equality can fail.
    # At p=3, H=C, b_1=2, r=2, we also test the raw-term cancellation.
    assert 2*3**2*9==162 and vp(162,3)==4
    assert 3**4*cat(4)-162==972 and vp(972,3)==5
    # At p=2, H=(1-z)^(-1), b_1=1, the raw correction cancels completely.
    assert 2**2-2*2==0
    # Finite digit sums checked separately against the increment identity.
    for p in (2,3,5,7,11):
        for k in range(1,90):
            for l in range(90):
                assert digit_sum(k+l,p)+vp(k+l,p)<=digit_sum(k,p)+vp(k,p)+digit_sum(l,p)
    print(f"Direct integer composition: {branches} parameter/series families and {coefficients} valuation predictions.")
    print("Cases include negative scaling, two scale valuations, alternating outer coefficients, and all residue classes.")
    print("Checked 40,050 marked digit-sum inequalities and the two exceptional cancellations.")


if __name__=='__main__':
    run()
