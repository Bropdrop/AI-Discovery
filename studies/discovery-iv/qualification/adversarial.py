"""Exact finite checks from the source equations, using only the Python standard library."""
import math
from pathlib import Path

def require(condition, message):
    if not condition:
        raise ValueError(message)

def catalan(n):
    return math.comb(2*n, n)//(n+1)

def v(p, n):
    if n == 0:
        raise ValueError("order at zero")
    e = 0
    while n % p == 0:
        e += 1
        n //= p
    return e

def convolution(a, b, n):
    return sum(a[k]*b[n-k] for k in range(n+1))

def hanna(limit):
    a, square, cube, fourth = [1], [1], [1], [1]
    for n in range(1,limit+1):
        a.append(cube[n-1]+(fourth[n-2] if n>=2 else 0))
        square.append(convolution(a,a,n))
        cube.append(convolution(a,square,n))
        fourth.append(convolution(square,square,n))
    return a

def derivative_terms(N):
    terms = []
    for k in range(1,N//2+1):
        j = N-2*k
        q, rem = divmod(2*k*math.comb(2*j+2*k,j),2*j+2*k)
        require(rem==0, ('Catalan power integrality',k,j))
        terms.append(2**j*catalan(k-1)*q)
    return 2**(N-1)*catalan(N-1),terms

def main():
    a = hanna(384)
    source = Path(__file__).parent/'data/b186997.txt'
    rows=[tuple(map(int,line.split('#')[0].split())) for line in source.read_text().splitlines()
          if line.split('#')[0].strip()]
    require([i for i,_ in rows]==list(range(101)) and all(a[i]==x for i,x in rows),"OEIS table")
    for i,x in enumerate(a):
        n=i//2
        expect=(n+1).bit_count()-1 if i%2 else (0 if n==0 else 2+(n-1).bit_count())
        require(x>0 and v(2,x)==expect,('binary',i))
        if i%2: require(v(2,x)==v(2,catalan(i))==v(2,catalan(n)),('odd',i))
        if i%2==0 and n>=2: require(v(2,x)==3+v(2,catalan(n-2)),('even',i))
    for N in range(2,193):
        u,T=derivative_terms(N)
        require(u-sum(T)==a[N-1],('expansion',N))
        require(v(2,T[-1])<min([v(2,u)]+[v(2,z) for z in T[:-1]]),('minimum',N))
    for p in [3,5,7,11,13]:
        witness=next(i for i in range(1,len(a),2) if v(p,a[i])!=v(p,catalan(i)))
        print(f'Copying the odd-index Catalan order to p={p} fails at index {witness}: orders {v(p,a[witness])} and {v(p,catalan(witness))}.')
    print('A186997: all 101 published terms, both index formulas through index 384, and all expansion summands in degrees 2 through 192 passed.')
    tests=0
    for d in range(1,65):
        common=0
        L=1
        for N in range(1,61):
            i=N+1
            denominator=(d-1)*i+1
            coeff,rem=divmod(math.comb(d*i,i),denominator)
            require(rem==0,('Fuss integrality',d,i))
            common=math.gcd(common,coeff)
            L=math.lcm(L,N)
            require(common==d//math.gcd(d,L),('prefix',d,N,common))
            tests+=1
    print(f'Prefix gcd: {tests} integer identities, including arity one and N larger than d.')
    d=12
    boundary=[math.comb(d*i,i)//((d-1)*i+1) for i in range(2,6)]
    require([math.gcd(*boundary[:j]) for j in range(1,5)]==[12,6,2,1],'arity twelve boundary')
    print('Sharp truncation: at arity 12, N=1,2,3,4 the prefix gcd is 12,6,2,1. An empty prefix has gcd 0.')
    require(math.comb(4,2)%4==2,'composite Frobenius counterexample')
    print('Modulo 4 the x^2 coefficient of (1+x)^4 is 2. The unqualified Frobenius substitution fails.')

if __name__=='__main__':
    main()
