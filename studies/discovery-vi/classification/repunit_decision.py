"""Decide exact positive repunit support of S=xP(S) over Z/m for arbitrary finite P.

Polynomial coefficients are ascending. Digits are processed least significant first.
No search horizon or probabilistic test is used. The generic finite state space can
be large at high prime powers; all states in the construction are reached on demand.
"""
import argparse
from collections import deque
from dataclasses import dataclass
import json


def prime_powers(n):
    if n < 2:
        raise ValueError("the modulus must exceed one")
    answer = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            a = 0
            while n % p == 0:
                n //= p
                a += 1
            answer.append((p, a))
        p = 3 if p == 2 else p + 2
    if n > 1:
        answer.append((n, 1))
    return answer


def _check_base(base):
    if base < 2:
        raise ValueError("base must be at least 2")


def digits(n, base):
    _check_base(base)
    if n < 0:
        raise ValueError("coefficient index must be nonnegative")
    word = []
    while n:
        n, r = divmod(n, base)
        word.append(r)
    return word


def number(word, base):
    _check_base(base)
    n = 0
    for r in reversed(word):
        n = base*n+r
    return n


def is_repunit(n, d):
    _check_base(d)
    if n <= 0:
        return False
    while n > 0:
        n, digit = divmod(n, d)
        if digit != 1:
            return False
    return True


# A sparse bivariate polynomial is stored as a sorted tuple of (x-degree,y-degree,residue).
def poly(terms, m):
    grouped = {}
    for i, j, c in terms:
        grouped[i,j] = (grouped.get((i,j), 0) + c) % m
    return tuple((i,j,c) for (i,j),c in sorted(grouped.items()) if c)


def mul(a, b, m):
    return poly(((i+k,j+l,c*t) for i,j,c in a for k,l,t in b), m)


def power(a, e, m):
    b = ((0,0,1),)
    while e:
        if e & 1:
            b = mul(a,b,m)
        e //= 2
        if e:
            a = mul(a,a,m)
    return b


@dataclass
class Automaton:
    base: int
    transitions: list
    outputs: list

    def coefficient(self, n):
        s = 0
        for digit in digits(n,self.base):
            s = self.transitions[s][digit]
        return self.outputs[s]


def coefficient_automaton(coefficients, p, a):
    """Furstenberg diagonal and prime-power Cartier transitions for the actual source."""
    if a < 1 or prime_powers(p) != [(p,1)]:
        raise ValueError("a positive exponent and prime base are required")
    m = p**a
    M = m//p
    Q = poly([(0,0,1)] + [(1,j,-c) for j,c in enumerate(coefficients)],m)
    numerator = poly([(0,1,1)] + [(1,j+1,-j*c) for j,c in enumerate(coefficients) if j],m)
    start = mul(numerator,power(Q,M-1,m),m)
    multiplier = power(Q,(p-1)*M,m)
    states = [start]
    ids = {start:0}
    outputs, transitions = [], []
    for state in states:
        outputs.append(next((v for i,j,v in state if i==j==0),0))
        branches = [[] for _ in range(p)]
        for i,j,c in mul(state,multiplier,m):
            if i%p == j%p:
                branches[i%p].append((i//p,j//p,c))
        row = []
        for terms in branches:
            target = tuple(terms)
            if target not in ids:
                ids[target] = len(states)
                states.append(target)
            row.append(ids[target])
        transitions.append(row)
    return Automaton(p,transitions,outputs)


def _canonical_graph(A):
    """Reachable canonical-word states and one shortest path to each state."""
    start = (0,False)
    predecessors = {start:None}
    states = [start]
    edges, reverse = {}, {}
    for s in states:
        row = []
        for r, target in enumerate(A.transitions[s[0]]):
            u = (target, r!=0)
            row.append(u)
            reverse.setdefault(u,[]).append((s,r))
            if u not in predecessors:
                predecessors[u] = (s,r)
                states.append(u)
        edges[s] = row
    accept = {s for s in states if s[1] and A.outputs[s[0]]}
    back = {s:None for s in accept}
    queue = deque(accept)
    while queue:
        s = queue.popleft()
        for prev,r in reverse.get(s,[]):
            if prev not in back:
                back[prev] = (s,r)
                queue.append(prev)
    return start, edges, predecessors, accept, back


def _path(parents, s, reverse=True):
    word = []
    while parents[s] is not None:
        s,r = parents[s]
        word.append(r)
    return word[::-1] if reverse else word


def off_base(A,d):
    """List a finite contained support, or return a proved counterexample to containment."""
    start, edges, parents, accept, good = _canonical_graph(A)
    active = set(good)
    if not active:
        return [],None
    # Peel states of indegree zero. A surviving state has a surviving predecessor.
    indeg = {s:0 for s in active}
    for s in active:
        for t in edges[s]:
            if t in active:
                indeg[t] += 1
    queue = deque(s for s in active if not indeg[s])
    while queue:
        s = queue.popleft()
        active.remove(s)
        for t in edges[s]:
            if t in active:
                indeg[t] -= 1
                if indeg[t]==0:
                    queue.append(t)
    if active:
        pred = {}
        for s in sorted(active):
            for r,t in enumerate(edges[s]):
                if t in active:
                    pred[t] = (s,r)
        s = min(active)
        seen = set()
        while s not in seen:
            seen.add(s)
            s = pred[s][0]
        cycle = []
        t = s
        while True:
            t,r = pred[t]
            cycle.append(r)
            if t==s:
                break
        cycle.reverse()
        prefix, suffix = _path(parents,s), _path(good,s,False)
        indices = [number(prefix+cycle*j+suffix,A.base) for j in range(3)]
        n0,n1,n2 = indices
        if not (n0<n1<n2 and n2-n1==A.base**len(cycle)*(n1-n0)):
            raise AssertionError("Invalid pumping certificate")
        for n in indices:
            if not is_repunit(n,d):
                return [],{"index":n,"component_residue":A.coefficient(n),
                           "pump_indices":indices,"pump_length":len(cycle)}
        raise AssertionError("Incompatible-base repunit gap obstruction violated")
    contained = []
    stack = [(start,0,1)]
    while stack:
        s,n,place = stack.pop()
        if s in accept:
            if not is_repunit(n,d):
                return [],{"index":n,"component_residue":A.coefficient(n)}
            contained.append(n)
        for r,t in enumerate(edges[s]):
            if t in good:
                stack.append((t,n+r*place,place*A.base))
    return sorted(contained),None


def _finite_trie(values,p):
    edges = [{}]
    final = set()
    for n in values:
        t = 0
        for r in digits(n,p):
            if r not in edges[t]:
                edges[t][r]=len(edges)
                edges.append({})
            t=edges[t][r]
        final.add(t)
    return edges,final


def _on_base(A,r,extra):
    p=A.base
    trie,final=_finite_trie(extra,p)
    # Phase -2 is the initial state, -1 is dead, and 0 accepts a completed block.
    def phase_step(q,v):
        if q==-1:
            return -1
        if q==-2 or q==r-1:
            return 0 if v==1 else -1
        return q+1 if v==0 else -1
    start=(0,-2,0,False)
    seen={start}
    queue=deque([(start,0,1)])
    while queue:
        (s,q,t,canonical),n,place=queue.popleft()
        if canonical and ((bool(A.outputs[s]) or t in final)!=(q==0)):
            return n,len(seen)
        for v,u in enumerate(A.transitions[s]):
            z=(u,phase_step(q,v),trie[t].get(v,-1) if t!=-1 else -1,v!=0)
            if z not in seen:
                seen.add(z)
                queue.append((z,n+place*v,place*p))
    return None,len(seen)


def decide(coefficients,m,d):
    if d<2 or m<2:
        raise ValueError("require m,d >= 2")
    factors=prime_powers(d)
    base,r=factors[0] if len(factors)==1 else (None,None)
    extra=set()
    local={}
    chosen=None
    for p,a in prime_powers(m):
        A=coefficient_automaton(coefficients,p,a)
        local[str(p**a)]={"prime":p,"states":len(A.outputs)}
        if p==base:
            chosen=A
            continue
        finite,bad=off_base(A,d)
        if bad:
            return {"equals":False,"reason":"extra coefficient in a foreign base",
                    "component":p**a,"witness":bad,"components":local}
        extra.update(finite)
        local[str(p**a)]["finite_support"]=finite
    if chosen is None:
        n=1
        while n in extra:
            n=d*n+1
        return {"equals":False,"reason":"missing repunit after finite component union",
                "witness":{"index":n},"components":local}
    n,visited=_on_base(chosen,r,extra)
    result={"equals":n is None,"components":local,"product_states_visited":visited}
    if n is not None:
        result["witness"]={"index":n,"target_nonzero":is_repunit(n,d)}
    return result


def equivalent_primary(P,Q,p,a,values=False):
    """Decide equality of all coefficient values or of nonzero supports at one prime power."""
    A=coefficient_automaton(P,p,a)
    B=coefficient_automaton(Q,p,a)
    seen={(0,0)}
    queue=deque([((0,0),0,1)])
    while queue:
        (s,t),n,place=queue.popleft()
        left,right=A.outputs[s],B.outputs[t]
        if (left!=right if values else bool(left)!=bool(right)):
            return False,n
        for v in range(p):
            u=A.transitions[s][v],B.transitions[t][v]
            if u not in seen:
                seen.add(u)
                queue.append((u,n+place*v,place*p))
    return True,None


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--modulus",type=int,required=True)
    ap.add_argument("--base",type=int,required=True)
    ap.add_argument("--coefficients",type=int,nargs="+",required=True,help="Ascending powers, starting at the constant")
    args=ap.parse_args()
    print(json.dumps(decide(args.coefficients,args.modulus,args.base),indent=2))
