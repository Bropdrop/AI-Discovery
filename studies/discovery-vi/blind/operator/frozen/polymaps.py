"""Exact, bounded polynomial arithmetic. No source text is evaluated as Python."""
import ast
from math import comb
import re

MAX_POWER = 32
MAX_DEGREE = 64
MAX_TERMS = 1100

class Unsupported(ValueError):
    pass

def tidy(values):
    values = list(values)
    while values and not values[-1]:
        values.pop()
    return values

def add(a, b, sign=1):
    result = a.copy()
    for idx, v in b.items():
        result[idx] = result.get(idx, 0) + sign*v
        if result[idx] == 0:
            del result[idx]
    return result

ONE = {(0,0):1}

def multiply(a,b):
    if len(a)*len(b)>MAX_TERMS:
        raise Unsupported("polynomial expansion budget")
    out = {}
    for (i,j),u in a.items():
        for (k,l),v in b.items():
            key=i+k,j+l
            if max(key)>MAX_DEGREE:
                raise Unsupported("polynomial degree budget")
            out[key]=out.get(key,0)+u*v
    return {k:v for k,v in out.items() if v}

def power(a,n):
    out=ONE
    while n:
        if n%2: out=multiply(out,a)
        n//=2
        if n: a=multiply(a,a)
    return out

def parse(source, initial):
    source=re.sub(r'A\(\s*x\s*\)', 'Y',source).strip().replace('^','**')
    if not re.fullmatch(r'[0-9xY+*/()\s-]+', source):
        raise Unsupported("unsupported source notation")
    try: node=ast.parse(source,mode='eval').body
    except SyntaxError: raise Unsupported("unsupported source notation") from None
    def walk(n):
        if isinstance(n,ast.Constant) and type(n.value) is int:
            return ({(0,0):n.value} if n.value else {}),ONE
        if isinstance(n,ast.Name) and n.id in ['x','Y']:
            return ({(1,0) if n.id=='x' else (0,1):1},ONE)
        if isinstance(n,ast.UnaryOp) and isinstance(n.op,(ast.UAdd,ast.USub)):
            a,b=walk(n.operand)
            return (add({},a,-1) if isinstance(n.op,ast.USub) else a),b
        if not isinstance(n,ast.BinOp): raise Unsupported("unsupported source notation")
        a,b=walk(n.left)
        if isinstance(n.op,ast.Pow):
            if not isinstance(n.right,ast.Constant) or type(n.right.value) is not int or not 0<=n.right.value<=MAX_POWER:
                raise Unsupported("exponent outside grammar")
            return power(a,n.right.value),power(b,n.right.value)
        c,d=walk(n.right)
        if isinstance(n.op,ast.Add): return add(multiply(a,d),multiply(b,c)),multiply(b,d)
        if isinstance(n.op,ast.Sub): return add(multiply(a,d),multiply(b,c),-1),multiply(b,d)
        if isinstance(n.op,ast.Mult): return multiply(a,c),multiply(b,d)
        if isinstance(n.op,ast.Div):
            if sum(v*initial**j for (i,j),v in c.items() if i==0)==0:
                raise Unsupported("denominator vanishes at source constant")
            return multiply(a,d),multiply(b,c)
        raise Unsupported("unsupported source notation")
    return walk(node)

def translate(a,c):
    """Coefficients of the univariate polynomial a(c+z), in ascending order."""
    return tidy(sum(a[i]*comb(i,j)*c**(i-j) for i in range(j,len(a))) for j in range(len(a)))

def divide_exact(a,b):
    if not b: raise Unsupported("zero normalization factor")
    a=tidy(a);q=[0]*max(0,len(a)-len(b)+1)
    while len(a)>=len(b):
        shift=len(a)-len(b)
        v,rem=divmod(a[-1],b[-1])
        if rem: raise Unsupported("nonintegral or nonpolynomial quotient")
        q[shift]=v
        for j,c in enumerate(b): a[shift+j]-=v*c
        a=tidy(a)
    if a: raise Unsupported("nonintegral or nonpolynomial quotient")
    return tidy(q)

def normalize(equation,initial):
    """Return translated rows for U=A−A(0)=x F(x,U) and the canceled H(A(0)+U)."""
    lhs,rhs=equation.split('=')
    a,b=parse(lhs,initial);c,d=parse(rhs,initial)
    poly=add(multiply(a,d),multiply(c,b),-1)
    xs=range(max((i for i,j in poly),default=0)+1)
    rows=[translate([poly.get((i,j),0) for j in range(max((j for k,j in poly if k==i),default=0)+1)],initial) for i in xs]
    base=rows[0]
    if not base: raise Unsupported("zero constant-in-x row")
    if base[0]!=0: raise Unsupported("source constant conflicts with equation")
    factor=tidy(base[1:])
    if not factor or factor[0]==0: raise Unsupported("singular source in characteristic zero")
    new=[divide_exact([-c for c in row],factor) for row in rows[1:]]
    while new and not new[-1]:new.pop()
    if not new: raise Unsupported("trivial constant fixed point")
    return new,factor

def umul(a,b,m):
    if not a or not b: return []
    out=[0]*(len(a)+len(b)-1)
    for i,c in enumerate(a):
        for j,v in enumerate(b):
            out[i+j]=(out[i+j]+c*v)%m
    return tidy(out)

def target(d,kind,m):
    if kind=='fuss': return [comb(d,j)%m for j in range(d+1)]
    if kind=='shifted': return [1]+[0]*(d-1)+[1]
    raise ValueError(kind)

def discrepancy(rows,model,modulus):
    """Use the substitution x=z/G(z) and a common denominator G(z)^D.

    The constant and first coefficient of T=xG(T) are 0 and 1. The first
    coefficient of F(x,T)-G(T) equals that of the cleared numerator. Since
    U-T = x(F(x,T)-G(T)) + x(U-T)Q, it appears one degree later in U-T.
    """
    degree=len(rows)-1
    powers=[[1]]
    for _ in range(degree):
        powers.append(umul(powers[-1],model,modulus))
    difference=list(rows[0])+[0]*max(0,len(model)-len(rows[0]))
    for j,c in enumerate(model): difference[j]-=c
    numerator=[]
    for i,row in enumerate([difference,*rows[1:]]):
        term=umul(row,powers[degree-i],modulus)
        numerator.extend([0]*max(0,len(term)+i-len(numerator)))
        for j,c in enumerate(term):
            numerator[i+j]=(numerator[i+j]+c)%modulus
    numerator=tidy(numerator)
    first=next(((i+1,c) for i,c in enumerate(numerator) if c),None)
    return first,numerator
