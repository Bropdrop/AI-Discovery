"""Compute selected pointed series by convolution in the original residue ring."""

from math import gcd


def source_coefficients(m, d, c, a, limit):
    power = [[0] * (limit + 1) for _ in range(d + 1)]
    for n in range(1, limit + 1):
        power[1][n] = ((c if n == 1 else 0) + a * power[d][n - 1]) % m
        for j in range(2, d + 1):
            power[j][n] = sum(power[j - 1][k] * power[1][n - k] for k in range(1, n)) % m
    return power[1]


def repunits(d, limit):
    r = 1
    while r <= limit:
        yield r
        r = d * r + 1


def main():
    limit = 180
    for m, d, c, a in ((24, 3, 2, 1), (6, 2, 3, 1), (16, 2, 16, 3), (4, 2, 2, 1)):
        q = m // gcd(m, c)
        w = a * c ** (d - 1)
        coeff = source_coefficients(m, d, c, a, limit)
        support = [n for n, x in enumerate(coeff) if x]
        if m in (6, 24):
            assert support == list(repunits(d, limit))
        elif q == 1:
            assert not support
        else:
            assert support == [1]
        print(f"m={m}, d={d}, c={c}, a={a}, q={q}, w={w};"
              f" nonzero (index,value) through {limit}: {[(n, coeff[n]) for n in support]}")


if __name__ == "__main__":
    main()
