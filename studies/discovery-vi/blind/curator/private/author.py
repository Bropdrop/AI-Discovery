"""Construct blind test cases independently from the fixed engine; no engine imports."""
from pathlib import Path
import datetime,hashlib,json,random,re,math
root=Path(__file__).resolve().parents[1];pub=root/'public';pri=root/'private';src=pri/'sources'
pin='091a90f51479669655f4e46343867ea2abd5d4ff'
def write(p,x):p.write_text(json.dumps(x,indent=2,sort_keys=True,ensure_ascii=False)+'\n')
def fuss(d,n):return math.comb(d*n,n)//((d-1)*n+1)
def T(k,d,n):
 if n==0:return 0
 if k=='fuss':return fuss(d,n)
 return fuss(d,(n-1)//d) if (n-1)%d==0 else 0
def coefpow(a,d,n):
 if n<0:return 0
 b=[1]+[0]*n
 for _ in range(d):b=[sum(b[i]*a[j-i] for i in range(j+1) if 0<=j-i<len(a)) for j in range(n+1)]
 return b[n]
def series(k,d,bump,n):
 a=[0]
 for i in range(1,n+1):
  z=a[:]
  if k=='fuss':z[0]=1
  val=(int(k=='shifted' and i==1)+coefpow(z,d,i-1))
  a.append(val+bump.get(i,0))
 return a
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
cases=[]
def add(group,k,d,m,status,rationale,terms,N,Fs=(),c=0,first=None,citations=(),source_id=None,offset=0,extra=()):
 cases.append(dict(group=group,k=k,d=d,m=m,status=status,rationale=rationale,terms=terms,N=N,Fs=Fs,c=c,first=first,citations=citations,source_id=source_id,offset=offset,extra=extra))
def oeis(a,mode,d,m,indices,truth,first=None):
 lines=(src/f'{a}.seq').read_text().splitlines()
 name=next(s[11:] for s in lines if s.startswith('%N '))
 ts=','.join(v[11:] for v in lines if v.startswith(('%S ','%T ','%U '))).replace(',,',',').strip(',')
 vals=list(map(int,ts.split(',')))[:30]
 fs=[lines[i-1][11:] for i in indices];url=f'https://github.com/oeis/oeisdata/blob/{pin}/seq/{a[:4]}/{a}.seq'
 sec='Exact binomial formula and classical Lagrange inversion give U=x(1+U)^d for the archived d.' if truth=='TRUE' else 'Archived initial coefficients disagree with the target at the indicated index, with agreement at each smaller index.'
 if first:assert next((n,(vals[n]-T(mode,d,n))%m) for n in range(1,len(vals)) if (vals[n]-T(mode,d,n))%m)!=None
 add('native_oeis',mode,d,m,truth,sec,vals,name,fs,c=vals[0],first=first,citations=[url]+[url+'#L'+str(i) for i in indices],source_id=a)
oeis('A002296','fuss',7,9,[31],'TRUE')
oeis('A002295','fuss',5,4,[34],'FALSE',[2,1])
oeis('A001006','fuss',2,2,[293],'FALSE',[3,1])
sch=(src/'A001003.seq').read_text().splitlines()
schidx=next(i for i,l in enumerate(sch,1) if l.startswith('%F ') and 'sqrt(1 - 6*x + x^2)' in l)
oeis('A001003','fuss',3,5,[schidx],'FALSE',[3,4])
# Variables below denote U=A−A(0). All algebraic source recursions have an explicit x in front.
def y(c):return 'A(x)' if c==0 else '(A(x)'+('+'+str(-c) if c<0 else '-'+str(c))+')'
def G(k,d,Y):return '(1+'+Y+')^'+str(d) if k=='fuss' else '(1+'+Y+'^'+str(d)+')'
def eq(s):return 'G.f. satisfies '+s+'.'
def terms(c,a):return [c,*a[1:]]
def xp(p):return 'x^'+str(p) if p<=32 else '(x^'+str(p//2)+'*x^'+str(p-p//2)+')'
for k,d,m,c,b,n in [('fuss',3,8,-2,16,5),('shifted',5,9,3,-27,4),('fuss',7,5,2,10,3),('shifted',4,4,0,12,7)]:
 Y=y(c);gs=G(k,d,Y);a=series(k,d,{n:b},20)
 add('integer_perturbation',k,d,m,'TRUE',f'The equation reduces to U=xG(U) modulo {m} because {b} is divisible by {m}. Successive coefficient extraction uniquely determines its solution.',terms(c,a),eq(f'{Y} = x*{gs} + ({b})*x^{n}'),c=c)
for k,d,m,c,h in [('shifted',3,8,2,2),('fuss',5,3,-1,3)]:
 Y=y(c);gs=G(k,d,Y)
 add('canceled_integral_factor',k,d,m,'TRUE',f'Over Z[[x]], the factor {h}+U has nonzero constant, so cancellation holds in this integral domain before reducing modulo {m}. The selected unit-normalized recurrence follows exactly.',[c]+[T(k,d,n) for n in range(1,21)],eq(f'({h}+{Y})*({Y}-x*{gs}) = 0'),c=c)
for k,d,m,c,n,b in [('shifted',7,8,0,31,6),('fuss',3,9,-1,44,12),('fuss',4,4,2,57,-10),('shifted',2,3,1,65,4)]:
 # A perturbation enters at degree n. For n=65 use x*x^32*x^32, still an honest source equation.
 p=('x*x^32*x^32' if n==65 else xp(n));Y=y(c);gs=G(k,d,Y);a=[T(k,d,i) for i in range(30)]
 add('long_prefix_polynomial',k,d,m,'FALSE',f'Because xG is x-adically contractive, the first nonzero difference U−T occurs at degree {n}; its coefficient is {b} modulo {m}. Agreement includes every smaller index.',terms(c,a),eq(f'{Y} = x*{gs} + ({b})*{p}'),c=c,first=[n,b%m])
# Stronger than a polynomial coefficient-generator: here U is defined exactly as T or T+x^N via independent binomial formula.
def modeltext(k,d):
 return (f'b(n)=binomial({d}n,n)/({d-1}n+1) for n>=1' if k=='fuss' else f'b(1+{d}j)=binomial({d}j,j)/({d-1}j+1) for j>=0, b(n)=0 at other n>=1')
for status,n,k,d,m,qualifier in [('FALSE',51,'fuss',4,9,'Conjecture: '),('FALSE',73,'shifted',3,8,''),('TRUE',0,'shifted',5,4,'')]:
 c=0;ts=[0]+[T(k,d,i) for i in range(1,31)]
 name='a(0)=0. For positive n let '+modeltext(k,d)+'. Then a(n)=b(n)'+(f'+[n equals {n}].' if n else '.')
 formula=(qualifier+'A(x) = x*'+G(k,d,'A(x)')+'.') if n else 'O.g.f.: coefficients of the inverse at the origin of the formal map z/(1+z^5).'
 rationale=(f'The defining coefficients explicitly add one only at n={n}. The auxiliary formula is therefore false as a formula about the source despite passing the entire archived prefix.' if n else 'The stated binomial subsequence is exactly the coefficient formula for the unique T=x(1+T^5).')
 add('source_claim_disagreement' if n else 'unsupported_true_representation',k,d,m,status,rationale,ts,name,[formula],first=[n,1] if n else None)
for k,d,m,c in [('fuss',2,5,0),('shifted',4,3,0)]:
 # Distinct nonzero defect early in the supported syntax, with odd or negative representatives.
 n,b=(3,-2) if d==2 else (4,7);a=series(k,d,{n:b},15)
 add('early_negative',k,d,m,'FALSE',f'The unique triangular recurrence first differs at degree {n} by {b} ≡ {b%m} modulo {m}.',terms(c,a),eq(f'A(x) = x*{G(k,d,"A(x)")} + ({b})*x^{n}'),first=[n,b%m])
# Research-generated reductions of explicitly open propositions to series comparisons. No claim these exact series were previously posed.
opened=[('fuss',3,5,'odd-perfect','n is an odd positive perfect number','Every nonzero indicator is 1 modulo 5. Equality for every n holds exactly when no odd perfect number exists. For n≤30 the divisors can be summed directly.','https://mathworld.wolfram.com/OddPerfectNumber.html',True),
        ('shifted',4,8,'Goldbach','n is an even integer at least 4 with no decomposition into two primes','Equality is equivalent to strong Goldbach. Direct checks of the even n≤30 give sums of two primes.','https://mathworld.wolfram.com/GoldbachConjecture.html',False),
        ('fuss',2,3,'Carmichael totient','the equation phi(j)=n has exactly one positive integer solution j','Equality is equivalent to Carmichael’s totient conjecture. For n≤30 it suffices to check j≤2n², since phi(j)≥sqrt(j/2).','https://mathworld.wolfram.com/CarmichaelsTotientFunctionConjecture.html',False),
        ('shifted',5,9,'twin-prime infinitude','there are no twin primes p,p+2 with p greater than n','Equality holds exactly when twin primes are infinite. For n≤30 the pair (41,43) makes each indicator zero.','https://mathworld.wolfram.com/TwinPrimeConjecture.html',True)]
for k,d,m,tag,prop,rationale,link,conditional in opened:
 ts=[0]+[T(k,d,i) for i in range(1,31)]
 name='a(0)=0. For n>0 let '+modeltext(k,d)+f'. Then a(n)=b(n)+1 when {prop}, and a(n)=b(n) otherwise.'
 fs=['Conjecture: A(x) = x*'+G(k,d,'A(x)')+'.'] if conditional else []
 add('open_predicate_reduction',k,d,m,'OPEN',rationale,ts,name,fs,citations=[link],extra=[tag])
# Store fixed opaque surrogate IDs. Neither input names nor enumeration order encodes gold class.
rng=random.Random(106987413);codes=rng.sample(range(810000,900000),len(cases))
catalog=[];targets=[];gold=[]
for num,case in zip(codes,cases):
 i='A'+str(num);o=pub/'seq'/i[:4];o.mkdir(exist_ok=True,parents=True)
 f=o/(i+'.seq');f.write_text(f'%S {i} '+','.join(str(n) for n in case['terms'])+'\n'+f"%N {i} "+case['N']+'\n'+''.join(f'%F {i} '+s+'\n' for s in case['Fs'])+f"%O {i} {case['offset']},1\n")
 catalog.append(['oeis-'+i.lower()]);targets.append(dict(id=i,kind=case['k'],d=case['d'],m=case['m']))
 gold.append(dict(id=i,truth=case['status'],source_group=case['group'],primary_source_id=case['source_id'],external_sources=case['citations'],open_predicate=case['extra'],first_difference=case['first'],mathematical_reason=case['rationale'],input_sha256=digest(f)))
write(pub/'catalog.json',{'rows':sorted(catalog)});write(pub/'targets.json',sorted(targets,key=lambda r:r['id']));write(pri/'gold.json',sorted(gold,key=lambda r:r['id']))
print(len(cases),'cases')
