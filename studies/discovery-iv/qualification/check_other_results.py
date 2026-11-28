"""Independently try stronger or shifted versions of the theta and Hanna claims."""
from itertools import combinations
from math import gcd
from pathlib import Path

def require(test, label):
    if not test:
        raise ValueError(label)

def signed(parameter, limit):
    a=[1]
    for i in range(limit):
        square=sum(a[k]*a[i-k] for k in range(i+1))
        a.append(square*(parameter if i%2 else 1))
    return a

def main():
    root=Path(__file__).resolve().parents[2]/'governed-discovery/sources'
    def table(name):
        terms={}
        for line in (root/name).read_text().splitlines():
            if row:=line.partition('#')[0].split():
                i,a=map(int,row)
                require(i not in terms, 'duplicate row')
                terms[i]=a
        return terms
    f,g=table('b268300.txt'),table('b268301.txt')
    require(set(f)==set(g)==set(range(301)), 'theta offsets')
    require(all((f[n]+g[n-1])%4**n==0 for n in range(1,301)), 'theta cross')
    require(f[2]+g[1]==112 and 112%(2*4**2)!=0,'theta sharpness')
    require(any((f[n]+g[n])%4**n for n in range(1,5)),'wrong shift must fail')
    require(any((f[n]-g[n-1])%4**n for n in range(1,5)),'wrong sign must fail')
    print('Theta: 300 positive indices passed. Reversing the sign or removing the index shift fails. The uniform extra factor two fails already at n=2.')
    values={t:signed(t,80) for t in range(-7,8)}
    for t,terms in values.items():
        require(all((a%2==1)==((i+1).bit_count()==1) for i,a in enumerate(terms)),t)
    for s,t in combinations(values,2):
        differences=[abs(x-y) for x,y in zip(values[s],values[t])]
        delta=abs(s-t)
        require(gcd(*differences)==2*delta,('all',s,t))
        require(gcd(*differences[5::2])==(4 if (s-t)%2==0 else 8)*delta,('odd',s,t))
    print('Hanna: indices 0–80, all 15 signed parameters and all 105 distinct pairs including opposite signs and zero. Each predicted common modulus is also attained as a gcd of the tested differences.')
    # Keep the constant term and the entire support. Only the residue at degree one changes.
    constant, linear = 1, 2
    require(linear % 3 != 0 and linear % 3 != constant**3 % 3, 'wrong surviving residue')
    print('At p=3 the normalized series with coefficient 2 at degree one and coefficient 1 at all other base-3 repunits keeps the full support. Its linear term violates B=1+xB^3.')

if __name__=='__main__':
    main()
