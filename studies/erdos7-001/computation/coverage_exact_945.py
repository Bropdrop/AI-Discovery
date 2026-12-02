"""Integer-only exhaustive upper certificate for maximum distinct-divisor cover.

Symmetries and dominated choices are the same as coverage_prefix_bound.py.
For each node, upper bound the eventual new union by the sum of the largest
individual remaining-class contributions. Branches whose upper bound does
not exceed the witness score can be discarded. A completed traversal proves
the bound; an interrupted traversal explicitly does NOT.
"""
import argparse
from collections import Counter
from math import gcd, prod
from time import perf_counter
import json

from fiber_caps import factor, divisors


def certify(target=754, seconds=45):
    start=perf_counter()
    deadline=start+seconds
    L=945
    primes=[3,5,7]
    universe=[n for n in range(L) if gcd(n,105)==1]
    full=(1<<len(universe))-1
    prime_covered=L-len(universe)
    target_residual=target-prime_covered
    ds=[9,15,21,27,35,45,63,105,135,189,315,945]
    groups=[]
    for d in ds:
        opts=[]
        rad=prod(factor(d))
        for a in range(d):
            if gcd(a,rad)!=1 or (d==9 and a!=1):
                continue
            mask=sum(1<<j for j,n in enumerate(universe) if n%d==a)
            opts.append((a,mask))
        groups.append(opts)
    counts=Counter()
    prunes=Counter()
    timed_out=False
    counterexample=None

    def dfs(depth, covered, path):
        nonlocal timed_out,counterexample
        counts[depth]+=1
        if sum(counts.values())%1024==0 and perf_counter()>deadline:
            timed_out=True
            return False
        remaining=full^covered
        ub=covered.bit_count()
        for j in range(depth,len(groups)):
            if ds[j]==945:
                ub+=int(bool(remaining))
            else:
                ub+=max((mask&remaining).bit_count() for a,mask in groups[j])
        if ub<=target_residual:
            prunes[depth]+=1
            return True
        if depth==len(groups):
            counterexample=path
            return False
        options=sorted(groups[depth],key=lambda am:(am[1]&remaining).bit_count(),reverse=True)
        for a,mask in options:
            if not dfs(depth+1,covered|mask,path+[(ds[depth],a)]):
                return False
        return True

    complete=dfs(0,0,[])
    return {"period":L,"target_total_coverage_upper_bound":target,
            "certified":complete,
            "timed_out":timed_out,
            "counterexample_to_target":counterexample,
            "nodes_by_depth":dict(sorted(counts.items())),
            "prunes_by_depth":dict(sorted(prunes.items())),
            "visited_nodes":sum(counts.values()),
            "elapsed_seconds":perf_counter()-start,
            "arithmetic":"Python integer bitsets and integer cardinalities only",
            "modulus_order":ds}


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--target",type=int,default=754)
    ap.add_argument("--seconds",type=float,default=45)
    args=ap.parse_args()
    assert 0<args.seconds<=50
    print(json.dumps(certify(args.target,args.seconds),indent=2))
