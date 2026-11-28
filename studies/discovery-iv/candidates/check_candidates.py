"""Independent arithmetic checks from source definitions. Standard-library Python."""
from math import comb, factorial
from pathlib import Path
import re

ROOT=Path(__file__).resolve().parent

def prefix(seq):
    values=[]
    for line in (ROOT/'sources'/(seq+'.seq')).read_text().splitlines():
        if line.startswith(('%S ','%T ','%U ')):
            values.extend(int(v) for v in line.split(' ',2)[2].split(',') if v)
    return values

def geometric_centers(d,maximum):
    row=[1]
    for n in range(maximum+1):
        yield row[d*n//2]
        nextrow=[]
        sliding=0
        for i in range(len(row)+d):
            sliding+=(row[i] if i<len(row) else 0)-(row[i-d-1] if 0<=i-d-1<len(row) else 0)
            nextrow.append(sliding)
        row=nextrow

def vp(z,p):
    if z==0: raise ValueError("zero valuation is infinite")
    k=0
    while z%p==0:
        z//=p;k+=1
    return k

def width_check():
    for d in range(65):
        vals=list(geometric_centers(d,20))
        for n,a in enumerate(vals):
            h=d*n//2
            if n:
                exact=sum((-1)**k*comb(n,k)*comb(n-1+h-k*(d+1),n-1) for k in range(h//(d+1)+1))
                assert a==exact
        for m in range(11):
            if (d+1)&d==0: assert vp(vals[2*m],2)==(d*m).bit_count()
        assert (vp(vals[2],2)==d.bit_count()) == ((d+1)&d==0)
    for r in range(7):
        d=2**r-1
        for i in range(d+1):
            assert sum((-1)**j*comb(d-j,j)*comb(d-2*j,i-j) for j in range(min(i,d-i)+1))==1
            assert vp(comb(d-i,i),2)==i.bit_count() if 2*i<=d else True
    published=prefix('A402341')
    assert list(geometric_centers(15,len(published)-1))==published
    print('Geometric centers: 65 widths × 21 exponents by two independent formulas; gamma identity through width 64.')

def luschny(n):
    if n%2:return 1+n.bit_count()
    if not n:return 1
    return {0:3,2:3,4:2,6:0,8:3,10:3,12:2,14:1}[n%16]

def zigzag_rows(N):
    row=[1]
    e=[1]
    for _ in range(N):
        acc=0;new=[0]
        for v in row[::-1]:
            acc+=v;new.append(acc)
        row=new;e.append(new[-1])
    return e

def factorial_convolution(N):
    e=zigzag_rows(N);a=[1,1]
    for n in range(N-1):
        a.append(sum(comb(n,j)**2*factorial(j)*e[j]*a[n+1-j] for j in range(n+1)))
    return a

def kurkov(N,bits=None):
    mask=2**bits-1 if bits else None
    row=[1];yield 1
    for n in range(1,N+1):
        new=[0,row[-1]]
        for k in range(2,n+1):
            term=new[-1]+(n-2)*row[n-k]
            new.append(term if mask is None else term&mask)
        row=new;yield row[-1]

def zigzag_check():
    assert list(kurkov(50))==factorial_convolution(50)
    source=prefix('A386381');assert list(kurkov(len(source)-1))==source
    a=prefix('A402435');assert [luschny(n) for n in range(len(a))]==a
    for n,z in enumerate(kurkov(2048,2050)):
        if n: assert vp(z,2)==n+1-luschny(n),(n,z)
    print('A402435: both independent exact source recurrences agree through n=50; original triangle confirms every predicted valuation through n=2048.')

def sqrt_minus_two(p,maximum):
    a=next(i for i in range(p) if (i*i+2)%p==0)
    modulus=p
    while modulus<=2*maximum**2+1:
        a+=(-(a*a+2)//modulus*pow(2*a,-1,p)%p)*modulus
        modulus*=p
        assert (a*a+2)%modulus==0
    return a,modulus

def quadratic_check():
    bound=300
    orig=prefix('A363410')
    real,imag=1,0;values=[0]
    for n in range(1,bound+1):
        real,imag=real-2*n*imag,imag+n*real
        values.append(imag)
    assert values[:len(orig)]==orig
    for p in (3,11,17,19,41):
        root,modulus=sqrt_minus_two(p,bound)
        a=b=0;tied=0;extra=0
        for k in range(1,bound+1):
            a+=vp((1+k*root)%modulus,p)
            b+=vp((1-k*root)%modulus,p)
            actual=vp(values[k],p)
            assert actual>=min(a,b)
            if a!=b:assert actual==min(a,b)
            else:
                tied+=1;extra=max(extra,actual-a)
        print('A363410: p=%d, through n=%d: %d tied orders; maximum observed excess on a tie %d.'%(p,bound,tied,extra))

if __name__=='__main__':
    width_check();zigzag_check();quadratic_check()
