"""Check the dyadic truncations against independent power-series convolution."""
from functools import cache
from math import comb


def valuation(n, p=2):
    assert n != 0
    n = abs(n)
    if p == 2:
        return (n & -n).bit_length() - 1
    result = 0
    while n % p == 0:
        n //= p
        result += 1
    return result


@cache
def catalan(n):
    return comb(2 * n, n) // (n + 1)


def term(h, r, i):
    k = h - i
    j = 2 * i + r
    numerator = 2 * k * comb(2 * (k + j), j)
    ballot, rem = divmod(numerator, 2 * (k + j))
    assert rem == 0
    return catalan(k - 1) * 2**j * ballot


def source(limit):
    a, square, cube, fourth = [1], [1], [1], [1]

    def product(f, g, n):
        return sum(f[i] * g[n - i] for i in range(n + 1))

    for n in range(1, limit + 1):
        a.append(cube[n - 1] + (fourth[n - 2] if n >= 2 else 0))
        square.append(product(a, a, n))
        cube.append(product(square, a, n))
        fourth.append(product(square, square, n))
    return a


def check():
    limit = 128
    a = source(2 * limit)
    assert a[:7] == [1, 1, 4, 19, 104, 614, 3816]
    rows = terms = edges = pivots = 0
    for h in range(1, limit + 1):
        for r in (0, 1):
            n = 2 * h + r
            t = [term(h, r, i) for i in range(h)]
            v = [valuation(value) for value in t]
            raw = 2 ** (n - 1) * catalan(n - 1)
            assert raw == 2 * t[-1]
            assert a[n - 1] == raw - sum(t)
            rows += 1
            z = a[n - 1]
            for i in range(h):
                j = 2 * i + r
                assert (v[i] + (h + i + r - 1).bit_count() + 1
                        == (h - i - 1).bit_count() + j + j.bit_count() + n.bit_count())
                terms += 1
                if i + 1 < h:
                    k = h - i
                    numerator = 4 * (k - 1) * (k + j) * (2 * k + 2 * j + 1)
                    denominator = (2 * k - 3) * (j + 1) * (j + 2)
                    assert t[i + 1] * denominator == t[i] * numerator
                    assert (v[i + 1] + i.bit_count() == v[i] + (i + 1).bit_count()
                            + valuation(h - i - 1) + valuation(h + i + r))
                    edges += 1
                if i >= 2 and i.bit_count() == 1:
                    assert z % 2 ** (v[i] + 1) == 2 ** v[i]
                    assert all(v[i] < later for later in v[i + 1:])
                    pivots += 1
                z += t[i]
    print(f"PASS | {rows} independent source coefficients, {terms} term orders, "
          f"{edges} all-prime term ratios and binary adjacent identities, {pivots} sharp cutoffs.")
    for h, r, cutoff, p, expected in ((3, 1, 1, 2, (7, 8)),
                                        (5, 1, 3, 2, (12, 11)),
                                        (18, 1, 14, 2, (36, 38)),
                                        (4, 1, 2, 3, (0, 2)),
                                        (4, 0, 2, 5, (1, 0))):
        t = [term(h, r, i) for i in range(h)]
        z = a[2 * h + r - 1] + sum(t[:cutoff])
        actual = valuation(t[cutoff], p), valuation(z, p)
        assert actual == expected
        print(f"Counterexample | p={p} h={h} r={r} L={cutoff} "
              f"first omitted order={actual[0]} residual order={actual[1]}")
    more = source(2 * (2**8 + 2))
    for q in range(5, 9):
        h = 2**q + 2
        cutoff = h - 4
        t = [term(h, 1, i) for i in range(h)]
        z = more[2*h] + sum(t[:cutoff])
        first = valuation(t[cutoff])
        assert [valuation(x) - first for x in t[cutoff:]] == [0, 1, 4-q, 5-q]
        assert valuation(z) == first + 4 - q
    print("Unbounded-deficit family checked at q=5,6,7,8 via independent source convolution.")
    assert a[5] == 614 and term(3, 0, 0) == 2 and term(3, 0, 1) == 56
    assert a[5] + 2 + 56 == term(3, 0, 2) == 672
    print("Boundary check | h=3, r=0, L=2: a5+2+56=672 has order 5.")


if __name__ == "__main__":
    check()
