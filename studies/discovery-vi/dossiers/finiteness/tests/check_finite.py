"""Finite-driver decision and independent polynomial fixed-point challenge tests."""
from itertools import product
from math import gcd


def factors(n):
    result = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            result[p] = result.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        result[n] = 1
    return result


def decide(m, a):
    q = m // gcd(m, a[0])
    return all(b * pow(a[0], j, p) % p == 0
               for p in factors(q) for j, b in enumerate(a[1:]))


def trim(a):
    while a and not a[-1]:
        a.pop()
    return a


def multiply(a, b, m):
    if not a or not b:
        return []
    z = [0] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            z[i + j] += u * v
    return trim([t % m for t in z])


def step(a, s, m):
    out = []
    for c in reversed(a):
        out = multiply(out, s, m)
        if out:
            out[0] = (out[0] + c) % m
        else:
            out = [c % m]
    return trim([0] + out)


def run():
    total = finite = nonunit = sharp = 0
    for m in range(1, 15):
        for a in product(range(m), repeat=3):
            pred = decide(m, a)
            q = m // gcd(m, a[0])
            e = max(factors(q).values(), default=0)
            s = []
            for _ in range(e):
                s = step(a, s, m)
            # Actual polynomial equality, with every degree retained.
            fixed = step(a, s, m) == s
            assert fixed == pred, (m, a, q, fixed)
            total += 1
            if fixed:
                finite += 1
                nonunit += gcd(m, a[0]) != 1
                d = len(trim(list(a))) - 1
                if q == 1:
                    assert not s
                else:
                    bound = 1 + max(d, 0) * (e - 1)
                    assert len(s) - 1 <= bound
                    sharp += len(s) - 1 == bound
    print(f"PASS | {total} quadratic-or-lower drivers across m=1..14, "
          f"{finite} exact polynomial fixed points, {nonunit} finite nonunit slopes.")
    print(f"{sharp} finite nonzero cases reached the stated linear degree bound.")
    for m, a, wanted in ((8, (2, 2, 1), True), (8, (2, 1, 0), False),
                           (12, (6, 2, 3), True), (6, (1, 2, 0), False),
                           (12, (0, 1, 0), True)):
        assert decide(m, a) == wanted
        print(f"m={m}, coefficients={a}, finite={wanted}")


if __name__ == "__main__":
    run()
