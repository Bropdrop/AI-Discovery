"""Independently verify the finite Markov certificates without solving the producer's linear system."""
from collections import deque
from fractions import Fraction
from math import gcd
from pathlib import Path
import json

def check(ok, text):
    if not ok:
        raise ValueError(text)

def verify_numerators(p, e, rows):
    """Reconstruct digit maps with dense rows in x and explicit y coefficient vectors."""
    q = p**e
    m = q//p
    # B = Q + y*P_y(xy,y).  Row i contains the coefficients of x^i by y degree.
    Q = ((1,), (-1,-3,-3,-1), (0,-1,-4,-6,-4,-1))
    B = ((1,1), (-1,-3,-6,-7,-3), (0,-1,-4,-10,-16,-13,-4))
    def normalize(term):
        result = []
        for row in term:
            row = [x % q for x in row]
            while row and not row[-1]: row.pop()
            result.append(tuple(row))
        while result and not result[-1]: result.pop()
        return tuple(result)
    def mul(a,b):
        if not a or not b: return ()
        c = [[0]*(max(map(len,a))+max(map(len,b))-1) for _ in range(len(a)+len(b)-1)]
        for i,row in enumerate(a):
            for j,u in enumerate(row):
                if u:
                    for k,other in enumerate(b):
                        for l,w in enumerate(other):
                            c[i+k][j+l] += u*w
        return normalize(c)
    def power(a,n):
        v=((1,),)
        for _ in range(n): v=mul(v,a)
        return v
    multiplier=power(Q,(p-1)*m)
    initial=mul(B,power(Q,m-1))
    assigned={0:initial}
    queue=deque([0])
    while queue:
        i=queue.popleft()
        data=assigned[i]
        output=data[0][0] if data and data[0] else 0
        check(output == rows[i][0],"dense diagonal output")
        expanded=mul(data,multiplier)
        for d,j in enumerate(rows[i][1]):
            child=normalize(row[d::p] for row in expanded[d::p])
            if j in assigned:
                check(child==assigned[j],"digit polynomial assignment")
            else:
                assigned[j]=child
                queue.append(j)
    check(len(assigned)==len(rows) and len(set(assigned.values()))==len(rows),"state coverage")


def main():
    records = json.loads(Path(__file__).with_name("cartier-certificate.json").read_text())
    for record in records:
        p, e = record["prime"], record["exponent"]
        q = p**e
        rows = record["rows"]
        verify_numerators(p, e, rows)
        classes = record["closed_classes"]
        labels = record["gcd_labels"]
        outputs = [row[0] for row in rows]
        nexts = [row[1] for row in rows]
        H = [[Fraction(s) for s in row[2]] for row in rows]
        def reach(seed):
            seen = set(seed)
            stack = list(seed)
            while stack:
                for nxt in nexts[stack.pop()]:
                    if nxt not in seen:
                        stack.append(nxt)
                        seen.add(nxt)
            return seen
        check(reach([0])==set(range(len(rows))),"unreachable state")
        terminal=set()
        for group, sym in zip(classes,record['scalar_actions'],strict=True):
            c=set(group)
            check(not terminal & c,"overlap")
            terminal |= c
            check(all(reach([s])==c for s in c),"not a closed communicating class")
            check(any(s in nexts[s] for s in c),"aperiodicity witness")
            g=gcd(outputs[group[0]],q)
            check(all(gcd(outputs[s],q)==g for s in c),"mixed class")
            for s in c:
                check(H[s]==[int(x==g) for x in labels],"boundary values")
            for u in range(1,q):
                if gcd(u,q)!=1: continue
                perm=dict(zip(group,sym[str(u)],strict=True))
                check(set(perm.values())==c,"permutation")
                for s in c:
                    check(outputs[perm[s]]==u*outputs[s]%q,"unit action on output")
                    check(nexts[perm[s]]==[perm[t] for t in nexts[s]],"unit action on transitions")
        for s in range(len(rows)):
            check(bool(terminal & reach([s])),"no path to an absorbing class")
            check(len(nexts[s])==p and outputs[nexts[s][0]]==outputs[s],"leading zero")
            for i in range(len(labels)):
                check(p*H[s][i]==sum(H[t][i] for t in nexts[s]),"harmonic equation")
        print('q',q,'states',len(rows),'gcd labels',labels,'absorption',list(map(str,H[0])))
    print('PASS | all dense polynomial transitions, graph, harmonic, aperiodicity and symmetry certificates')
if __name__=="__main__":
    main()
