"""Finite falsification and optional Lean source replay for weighted repunit support."""
import argparse
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import product
from math import comb, gcd, isqrt
import os
from pathlib import Path
import re
import subprocess
import tempfile


def require(ok, label, witness):
    if not ok:
        raise AssertionError((label, witness))


def prime(n):
    return n >= 2 and all(n % p for p in range(2, isqrt(n)+1))


def positive_power(n, p):
    while n > 1 and n % p == 0:
        n //= p
    return n == 1


def criterion(m, d, t):
    """Read the existential RHS literally. Allows t outside its least residue."""
    return any(prime(p) and m%p == 0 and t%p != 0 and t*t % (m//p) == 0
               and positive_power(d,p) for p in range(2,m+1))


@lru_cache(maxsize=None)
def repunits(d, limit):
    result = {0}
    k = 1
    while k <= limit:
        result.add(k)
        k = d*k + 1
    return result


@lru_cache(maxsize=None)
def fuss(d, limit):
    return tuple(comb(d*n,n)//((d-1)*n+1) for n in range(limit+1))


def pointed(m, driver, limit):
    """Coefficientwise solve S=xP(S) by Cauchy products, including nonunit slopes."""
    degree = len(driver)-1
    s = [0]
    powers = [[1]] + [s] + [[0] for _ in range(2,degree+1)]
    for n in range(1,limit+1):
        value = sum(a*powers[i][n-1] for i,a in enumerate(driver)) % m
        s.append(value)
        powers[0].append(0)
        for i in range(2,degree+1):
            powers[i].append(sum(s[j]*powers[i-1][n-j] for j in range(1,n-i+2)) % m)
    return s


def first_gap(values, support, start=0):
    return next((i for i in range(start,len(values)) if (values[i]!=0)!=(i in support)),None)


def weighted_sweep():
    limit = 512
    stats = Counter()
    latest = (-1,None)
    for d in range(2,25):
        exact = fuss(d,limit)
        support = repunits(d,limit)
        for m in range(2,97):
            residues = [a % m for a in exact]
            for t in range(m):
                predicted = criterion(m,d,t)
                require(predicted==criterion(m,d,t+3*m),'representative invariance',(m,d,t))
                mismatch = None
                power = 1
                for n,f in enumerate(residues):
                    if ((power*f)%m != 0) != (n in support):
                        mismatch = n
                        break
                    power = power*t % m
                require((mismatch is None)==predicted,'weighted support',(m,d,t,mismatch))
                stats['triples'] += 1
                stats['positive'] += predicted
                stats['composites'] += not prime(m)
                stats['composite_positive'] += predicted and not prime(m)
                if mismatch is not None and mismatch>latest[0]:
                    latest = (mismatch,(m,d,t))
    print('Weighted B; all 2<=m<=96, 2<=d<=24 and 0<=t<m:',dict(sorted(stats.items())))
    print('All predicted-positive B prefixes pass through degree 512. Latest separating degree among negative predictions:',latest)


def direct_weighted():
    count = 0
    limit = 26
    for m in range(2,19):
        for d in range(2,9):
            integral = fuss(d,limit)
            for t in range(m):
                # S=B-1 satisfies S=x*t*(1+S)^d, independently of Lagrange inversion.
                driver = tuple(t*comb(d,j)%m for j in range(d+1))
                s = pointed(m,driver,limit)
                expect = [(pow(t,n,m)*c)%m for n,c in enumerate(integral)]
                require([1]+s[1:]==expect,'direct weighted power equation',(m,d,t))
                count+=1
    print('Independent direct B recurrence, 2<=m<=18, 2<=d<=8, all weights, degrees 0..26:',count,'parameter triples')


def polynomial_sweep():
    stats = Counter()
    cache = {}
    for m in range(2,11):
        units = [c for c in range(1,m) if gcd(c,m)==1]
        for d in range(2,5):
            for tail in product(range(m),repeat=d):
                a = tail[-1]
                j = next((i for i,v in enumerate(tail,1) if v),None)
                shape = all(x==0 for x in tail[:-1])
                limit = 1+24*d if shape else d+1
                support = repunits(d,limit)-{0}
                for c in units:
                    driver = (c,)+tail
                    s = pointed(m,driver,limit)
                    weight = a * pow(c,d-1,m) % m
                    q = (1,)+tuple(v*pow(c,k-1,m)%m for k,v in enumerate(tail,1))
                    key = m,q,limit
                    if key not in cache:
                        cache[key]=pointed(m,q,limit)
                    norm = cache[key]
                    require(s==[c*x%m for x in norm],'unit normalization',(m,d,driver))
                    require((first_gap(s,support) is None)==(shape and criterion(m,d,weight)),
                            'bounded polynomial iff',(m,d,driver,first_gap(s,support)))
                    require(shape==all(s[i]==0 for i in range(2,d+1)),
                            'finite gap forces all middle driver coefficients zero',(m,d,driver))
                    if j:
                        require(s[j+1]==tail[j-1]*pow(c,j,m)%m and all(x==0 for x in s[2:j+1]),
                                'first surviving driver coefficient',(m,d,driver,j))
                    stats['drivers']+=1
                    stats['normalized']+=c==1
                    stats['unit_not_one']+=c!=1
                    stats['degree_less_than_bound']+=a==0
                    stats['exact_support_prefix']+=shape and criterion(m,d,weight)
    print('All polynomial tails, 2<=m<=10, 2<=d<=4, every unit slope:',dict(sorted(stats.items())))
    print('Non-binomial drivers separated by degree d; binomial drivers checked through degree 1+24d.')


def boundaries():
    m,d,t = 12,3,2
    values=[pow(t,n,m)*v%m for n,v in enumerate(fuss(d,55))]
    sample=[(i,v) for i,v in enumerate(values) if v]
    require(sample==[(0,1),(1,2),(4,4),(13,8),(40,4)],'composite values',sample)
    print('B=1+2xB^3 modulo 12; nonzero (index,value) through 55:',sample)
    for m,d,t,expected in [(24,3,2,2),(9,9,1,4),(6,2,1,2),(8,2,2,3)]:
        bs=[pow(t,n,m)*f%m for n,f in enumerate(fuss(d,40))]
        n=first_gap(bs,repunits(d,40))
        require(n==expected,'omitted arithmetic condition',(m,d,t,n,expected))
        print('Failed arithmetic condition, (m,d,t), first mismatch:',(m,d,t),n)
    # A small nilpotence case frustrates a check that only looks for extraneous terms.
    bs=[pow(2,n,4)*f%4 for n,f in enumerate(fuss(2,10))]
    require(first_gap(bs,repunits(2,10))==3,'missing repunit',bs)
    require(all(bs[n]==0 for n in range(2,11)),'eventual extinction',bs)
    print('Modulo 4, d=2,t=2, B has no extra support through degree 10 but first misses repunit 3.')
    # A degree-unbounded driver with exactly the same infinite support.
    driver=(1,0,0,8)+(0,)*8+(6,)
    s=pointed(12,driver,150)
    require(first_gap(s,repunits(3,150)-{0}) is None,'degree-bound counterexample',s)
    require([(n,x%4) for n,x in enumerate(s) if x%4]==[(1,1),(13,2)],'CRT inactive component',s)
    print('Beyond degree bound: P=1+8Y^3+6Y^12 modulo 12, positive ternary repunits through 150 and mod-4 component x+2x^13.')
    original=pointed(75,(2,0,0,5),121)
    canonical=pointed(75,(1,0,0,20),121)
    require(original==[2*v%75 for v in canonical] and
            first_gap(original,repunits(3,121)-{0}) is None and original[4]==40,
            'nontrivial effective unit weight',original)
    print('Unit slope 2 modulo 75 changes the top weight from 5 to 20; the degree-four source coefficient is 40.')
    hidden=pointed(6,(3,2,1),127)
    require(hidden==pointed(6,(3,0,1),127) and first_gap(hidden,repunits(2,127)-{0}) is None,
            'nonunit slope hides coefficient',hidden)
    print('Nonunit slope: x(3+2S+S^2) and x(3+S^2) modulo 6 agree through degree 127 at positive binary repunits.')
    require(pointed(4,(2,0,1),24)==[0,2]+[0]*23,'nilpotent slope',{})
    require(pointed(12,(0,4,3),24)==[0]*25,'zero slope',{})
    require(pointed(1,(0,0),6)==[0]*7,'zero ring',{})
    linear=[1]+pointed(4,(1,1),39)[1:]
    require(all(linear) and not criterion(4,1,1),'d=1 exclusion',linear)
    constant=[1]+pointed(6,(5,),10)[1:]
    require(first_gap(constant,{0,1}) is None,'d=0 separate support',constant)
    s=pointed(3,(1,1),30);tvals=pointed(3,(1,2),30)
    require(s[2]!=tvals[2] and all((a!=0)==(b!=0) for a,b in zip(s,tvals)),
            'support versus coefficient values',{})
    print('Other boundaries passed: zero ring, zero slope, nilpotent slope mod 4, d=0, d=1, and same support with different values over F3.')


def kernel(sources):
    names=['PolynomialRigidity','BoundedMultiplierGap','WeightedRepunit','WeightedSubstitution','UnitConstantNormalization']
    extra=[p.stem for p in sources.glob('PointedUnitSupport.lean')]+[p.stem for p in sources.glob('UnitPointed*.lean')]
    require(extra,'final unit-pointed module missing',sources)
    pending={module:(sources/(module+'.lean')).read_text() for module in names+sorted(set(extra))}
    built=set()
    with tempfile.TemporaryDirectory(prefix='audit-weighted-') as temp:
        dst=Path(temp)
        env=dict(os.environ,LEAN_PATH=str(dst)+os.pathsep+os.environ.get('LEAN_PATH',''))
        version=subprocess.check_output(['lean','--version'],text=True).strip()
        print('Compiler:',version)
        while pending:
            for name,source in list(pending.items()):
                imports=set(re.findall(r'^import\s+(\S+)',source,re.M))
                if imports.intersection(pending):
                    continue
                path=dst/(name+'.lean')
                path.write_text(source)
                run=subprocess.run(['lean','-DwarningAsError=true','-o',name+'.olean',path.name],
                                   cwd=dst,env=env,text=True,capture_output=True)
                if run.returncode: raise RuntimeError(run.stdout+run.stderr)
                found=re.findall(r"'([^'\n]+)' depends on axioms: \[(.*?)\]",run.stdout+run.stderr,re.S)
                require(len(found)==source.count('#print axioms'),'all declared axiom reports parsed',name)
                for theorem,axioms in found:
                    allowed={'propext','Classical.choice','Quot.sound'}
                    reported=set(re.findall(r'[\w.]+',axioms))
                    require(reported<=allowed,'unexpected axiom',(theorem,axioms))
                replay=subprocess.run(['leanchecker','-v',name],cwd=dst,env=env,text=True,capture_output=True)
                if replay.returncode: raise RuntimeError(replay.stdout+replay.stderr)
                print('Kernel-replayed',name,sha256(source.encode()).hexdigest(),';',len(found),'axiom sets within {propext, Classical.choice, Quot.sound}')
                built.add(name); del pending[name]
                break
            else:
                raise ValueError('cyclic local imports: '+str(list(pending)))
    require(bool(built),'no module compiled',{})


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean-sources',type=Path,help='optionally recompile the targeted modules; set PATH and LEAN_PATH to the published pins and compiled dependencies')
    args=parser.parse_args()
    weighted_sweep()
    direct_weighted()
    polynomial_sweep()
    boundaries()
    if args.lean_sources:
        kernel(args.lean_sources)
    print('PASS')
