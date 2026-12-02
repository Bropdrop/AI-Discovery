"""Exact exhaustive-prefix upper bound on maximum coverage for period 945.

Fix the prime classes to residue zero by CRT translation. Then all useful
other classes have residues coprime to the radical of their modulus. Scaling
by a unit modulo 945 normalizes the class modulo 9 to residue 1. Enumerate
the displayed prefix of remaining classes. For each choice, individually
maximize every tail class's new contribution, ignoring overlaps among tail
classes. The largest resulting number is a proved upper bound, not an exact
optimum unless matched by an independently checked witness.
"""
import argparse
from itertools import product
from math import gcd, prod
from collections import Counter
from time import perf_counter
import json
from fiber_caps import factor, divisors


def compute(prefix):
    start=perf_counter()
    period=945
    primes=list(factor(period))
    rad=prod(primes)
    universe=[n for n in range(period) if gcd(n,rad)==1]
    ds=[d for d in divisors(period) if d>1 and d not in primes]
    groups={}
    for d in ds:
        opts=[]
        for a in range(d):
            if gcd(a,prod(factor(d)))!=1:
                continue
            mask=sum(1<<j for j,n in enumerate(universe) if n%d==a)
            assert mask
            opts.append((a,mask))
        groups[d]=opts
    assert prefix[0]==9 and len(prefix)==len(set(prefix))
    groups[9]=[(a,m) for a,m in groups[9] if a==1]
    tail=[d for d in ds if d not in prefix]
    full=(1<<len(universe))-1
    best=-1
    arg=None
    counts=Counter()
    leaves=0
    for choice in product(*(groups[d] for d in prefix)):
        covered=0
        for a,m in choice:
            covered |= m
        remaining=full ^ covered
        bound=covered.bit_count()
        for d in tail:
            if d==period:
                bound += int(bool(remaining))
            else:
                bound += max((mask & remaining).bit_count() for a,mask in groups[d])
        bound=min(bound,len(universe))
        counts[bound]+=1
        if bound>best:
            best=bound
            arg=[{"modulus":d,"residue":a} for d,(a,m) in zip(prefix,choice)]
        leaves+=1
    assert leaves==prod(len(groups[d]) for d in prefix)
    return {"period":period, "prefix_moduli":prefix,
            "enumerated_prefix_assignments":leaves,
            "prime_classes_fixed_zero":primes,
            "modulus_9_fixed_residue":1,
            "prime_survivors":len(universe),
            "maximum_residual_upper_bound":best,
            "certified_total_coverage_upper_bound":period-len(universe)+best,
            "certified_uncovered_lower_bound":len(universe)-best,
            "maximizing_prefix":arg,
            "bound_histogram":dict(sorted(counts.items())),
            "elapsed_seconds":perf_counter()-start,
            "is_exact_optimum":False}


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--prefix",default="9,15,21,27,35")
    args=ap.parse_args()
    print(json.dumps(compute(list(map(int,args.prefix.split(',')))),indent=2))
