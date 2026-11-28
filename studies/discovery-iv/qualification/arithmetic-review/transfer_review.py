"""Inspect the generic transfer criterion for ordinary and singular inner series."""
from math import comb


def digits(n,p):
    s=0
    while n:
        n,d=divmod(n,p)
        s+=d
    return s


def v(n,p):
    if not n:
        return float('inf')
    t=0
    while n%p==0:
        n//=p
        t+=1
    return t


def power(H,M,n):
    # H*(H^M)'=M*H'*H^M gives an exact integer recurrence.
    a=[1]
    for j in range(1,n+1):
        z=sum(((M+1)*i-j)*H[i]*a[j-i] for i in range(1,min(j,len(H)-1)+1))
        q,r=divmod(z,j)
        assert not r
        a.append(q)
    return a


def logder(H,n):
    # Exact multiplication by H determines H'/H, one coefficient at a time.
    t=[]
    for j in range(n):
        deriv=(j+1)*H[j+1] if j+1<len(H) else 0
        t.append(deriv-sum(H[i]*t[j-i] for i in range(1,min(len(H)-1,j)+1)))
    return t


def main():
    checks=pass_cases=singular=carrychecks=0
    for p in [2,3,5,7,11]:
        for H in [[1],[1,p,1],[1,0,-3,2],[1,-2,4,-7,2],[1,p**2,-p,p+1]]:
            limit=24
            c={k:power(H,p*k,p*(limit-k)+p-1) for k in range(1,limit+1)}
            test=logder(H,p-1)
            for h in range(1,limit+1):
                for r in range(p):
                    terms=[(1 if k%3 else -1)*(1+p*k)*p**(digits(k,p)-1)
                           *(-p)**(p*(h-k)+r)*c[k][p*(h-k)+r] for k in range(1,h+1)]
                    order=v(sum(terms),p)
                    bound=digits(h,p)-1 if r==0 else r+digits(h,p)+v(h,p)
                    unit=(r==0 or test[r-1]%p!=0)
                    assert order>=bound and (order==bound)==unit
                    assert all(v(t,p)>=bound+(p-1)*(h-k) for k,t in enumerate(terms[:-1],1))
                    checks+=1
                    pass_cases+=unit
                    singular+=not unit
        if p==2:continue
        for h in {1,p,2*p-1,p**2-1,p**4-1,p**6-1}:
            for r in range(1,p):
                correction=(1+v(h+1,p)) if 2*r>=p else 0
                for l in {0,1,2,3,4,max(h//2,1),h-1}:
                    if not 0<=l<h:continue
                    j=p*l+r
                    complement=p*h+r
                    cv=(digits(j,p)+digits(complement,p)-digits(j+complement,p))//(p-1)
                    assert cv>=correction and (l!=0 or cv==correction)
                    carrychecks+=1
    print('PASS',checks,'direct formal composition orders;',pass_cases,'unit branches and',singular,'singular branches.')
    print('PASS',carrychecks,'Catalan carry checks, including h = p^6 - 1, p in {3,5,7,11}.')
    print('All earlier summands met the asserted uniform strict gap.')

if __name__=='__main__':
    main()
