"""Exact mixed-prime-support Shearer certificates.

For each prime p, first exclude the one available residue class at every pure
power p^a.  The surviving marginal density is at least (p-2)/(p-1).  Group all
remaining classes by prime support S (|S| >= 2).  Their conditional probability
is bounded by product(1/(p-2) for p in S).  Events on disjoint supports are
independent.  The independence polynomial of this intersection graph is a
sum over collections of pairwise disjoint blocks S of size >= 2.

All arithmetic is exact.  These are independently reproduced restricted
obstructions using known methods; no novelty claim is made.
"""

from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import prod
import json


def qstr(x):
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


def certificate(primes):
    r = tuple(Fraction(1, p - 2) for p in primes)

    @lru_cache(None)
    def weight(mask):
        return prod(r[i] for i in range(len(r)) if mask >> i & 1)

    @lru_cache(None)
    def Q(mask):
        if not mask:
            return Fraction(1)
        first = mask & -mask
        rest = mask ^ first
        ans = Q(rest)  # The first coordinate belongs to no chosen block.
        sub = rest
        while sub:
            block = sub | first
            ans -= weight(block) * Q(rest ^ sub)
            sub = (sub - 1) & rest
        return ans

    full = (1 << len(primes)) - 1
    all_values = [Q(mask) for mask in range(full + 1)]
    pure_survival = prod(Fraction(p - 2, p - 1) for p in primes)
    union_gap = 2 + sum(r) - prod(1 + x for x in r)
    valid = all(q > 0 for q in all_values)
    return {
        "primes": primes,
        "pure_power_survivor_density_lower_bound": qstr(pure_survival),
        "conditional_union_bound_gap": qstr(union_gap),
        "Q_full": qstr(Q(full)),
        "all_prime_subset_checks": len(all_values),
        "all_Q_strictly_positive": valid,
        "smallest_Q": qstr(min(all_values)),
        "uncovered_density_lower_bound": qstr(pure_survival * Q(full)) if valid else None,
        "subset_Q": [
            {"primes": [p for i, p in enumerate(primes) if mask >> i & 1],
             "Q": qstr(Q(mask))}
            for mask in range(full + 1)
        ],
    }


def polynomial_check(primes):
    """Independent elementary-symmetric check for <= 6 coordinates."""
    r = [Fraction(1, p - 2) for p in primes]
    # Signed counts of partitions into blocks of size >= 2.
    coeff = [1, 0, -1, -1, 2, 9, 9]
    return sum(coeff[k] * sum(prod(c) for c in combinations(r, k))
               for k in range(len(primes) + 1))


if __name__ == "__main__":
    families = [[3,5,7], [3,5,7,11]] + [[3,5,7,11,p] for p in [13,17,19,23,29,31]]
    certs = [certificate(ps) for ps in families]
    for c in certs:
        assert Fraction(c["Q_full"]) == polynomial_check(c["primes"])
    print(json.dumps({
        "scope": "Known-method restricted-prime-support certificates; no full solution or novelty claim.",
        "method": "Exact Shearer independent-set polynomials after excluding pure prime powers.",
        "certificates": certs,
    }, indent=2))
