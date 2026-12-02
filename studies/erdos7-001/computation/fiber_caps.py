"""Exact elementary CRT bounds for distinct odd covering systems.

All arithmetic establishing the bounds is rational/integer.  No search result
from this file is a claim of mathematical novelty.
"""

from fractions import Fraction
from itertools import product
from math import gcd, prod
import json


def factor(n):
    out = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def divisors(n):
    fs = factor(n)
    return sorted(prod(p ** a for (p, _), a in zip(fs.items(), aa))
                  for aa in product(*(range(e + 1) for e in fs.values())))


def rational_string(q):
    return str(q.numerator) if q.denominator == 1 else f"{q.numerator}/{q.denominator}"


def infinite_prime_support_bound(primes):
    """Lower bound for uncovered density for every finite distinct family.

    Assumes all moduli > 1 have prime factors in `primes`.  Enlarge the family
    by missing prime classes, translate by CRT so their residues are all zero,
    and bound the contribution of every remaining possible modulus to the
    surviving prime fibres.  The strict finite/geometric-sum gap is discarded,
    so the returned closed bound is conservative.
    """
    u = prod(Fraction(p - 1, p) for p in primes)
    tail = (prod(1 + Fraction(p, (p - 1) ** 2) for p in primes)
            - 1 - sum(Fraction(1, p - 1) for p in primes))
    return {"primes": primes,
            "prime_survivor_density": rational_string(u),
            "tail_capacity_relative_to_survivors": rational_string(tail),
            "uncovered_density_lower_bound": rational_string(u * (1 - tail)),
            "excludes_cover": tail < 1}


def finite_fiber_bound(period):
    fs = factor(period)
    primes = list(fs)
    rad = prod(primes)
    u = [x for x in range(period) if gcd(x, rad) == 1]
    nonprime = [d for d in divisors(period) if d > 1 and d not in primes]
    caps = []
    for d in nonprime:
        expected = len(u) * Fraction(1, prod(p ** (a - 1) * (p - 1)
                                             for p, a in factor(d).items()))
        assert expected.denominator == 1
        counts = [0] * d
        for x in u:
            counts[x % d] += 1
        actual = max(counts)
        assert actual == expected.numerator, (period, d, actual, expected)
        caps.append({"modulus": d, "capacity": actual})
    gap = len(u) - sum(row["capacity"] for row in caps)
    return {"period": period, "primes": primes,
            "prime_survivors": len(u), "tail_caps": caps,
            "uncovered_lower_bound": gap,
            "coverage_upper_bound": period - gap}


if __name__ == "__main__":
    print(json.dumps({
        "infinite_supports": [infinite_prime_support_bound(ps)
                              for ps in [[3,5,7], [3,5,11], [3,5,7,11], [3,7,11,13]]],
        "finite_periods": [finite_fiber_bound(n) for n in [945, 10395]],
    }, indent=2))
