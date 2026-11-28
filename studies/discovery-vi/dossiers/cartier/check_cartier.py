"""Compare Cartier digit machines with formal division and a closed diagonal."""
from functools import cache
from math import comb
from random import Random

ZERO = (0, 0)
ONE = {ZERO: 1}


def mul(left, right, modulus):
    product = {}
    for (i, j), x in left.items():
        for (k, l), y in right.items():
            index = (i + k, j + l)
            product[index] = (product.get(index, 0) + x * y) % modulus
    return {ij: c for ij, c in product.items() if c}


def power(poly, n, modulus):
    result = ONE
    while n:
        if n % 2:
            result = mul(result, poly, modulus)
        n //= 2
        if n:
            poly = mul(poly, poly, modulus)
    return result


def total_degree(poly):
    return max((i + j for i, j in poly), default=0)


def check_representation(p, exponent, numerator, denominator, max_index, expected=None):
    modulus = p ** exponent
    m = p ** (exponent - 1)
    start = mul(numerator, power(denominator, m - 1, modulus), modulus)
    multiplier = power(denominator, (p - 1) * m, modulus)
    bound = max(total_degree(start), m * total_degree(denominator))

    def unpack(state):
        return dict(state)

    def pack(poly):
        return tuple(sorted(poly.items()))

    @cache
    def step(state, digit):
        scaled = mul(unpack(state), multiplier, modulus)
        section = {(i // p, j // p): c for (i, j), c in scaled.items()
                   if i % p == digit and j % p == digit}
        assert all(i <= bound and j <= bound for i, j in section)
        return pack(section)

    # Direct rational-series division by a polynomial of constant term one.
    assert denominator[ZERO] == 1
    coeff = {}
    for i in range(max_index + 1):
        for j in range(max_index + 1):
            correction = sum(value * coeff[i-u, j-v] for (u, v), value in denominator.items()
                             if (u, v) != ZERO and u <= i and v <= j)
            coeff[i, j] = (numerator.get((i, j), 0) - correction) % modulus

    for n in range(max_index + 1):
        state = pack(start)
        quotient = n
        while quotient:
            quotient, digit = divmod(quotient, p)
            state = step(state, digit)
        result = unpack(state).get(ZERO, 0)
        assert result == coeff[n, n]
        if expected is not None:
            assert result == expected(n) % modulus
        assert unpack(step(step(state, 0), 0)).get(ZERO, 0) == result

    return max_index + 1


def main():
    rng = Random(891312)
    count = 0
    cases = 0
    for p, exponent in ((2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (5, 1)):
        q = p ** exponent
        count += check_representation(p, exponent, ONE, {ZERO: 1, (1, 0): q-1, (0, 1): q-1},
                                      64, lambda n: comb(2*n, n))
        cases += 1
        for _ in range(4):
            denominator = {(i, j): rng.randrange(q) for i in range(3) for j in range(3-i)}
            denominator[ZERO] = 1
            numerator = {(i, j): rng.randrange(q) for i in range(3) for j in range(3)}
            count += check_representation(p, exponent,
                                          {ij: c for ij, c in numerator.items() if c},
                                          {ij: c for ij, c in denominator.items() if c}, 64)
            cases += 1
    print(f"PASS: {cases} rational series and {count} indices; all matched formal division, "
          "including two extra high zero digits. Central binomial diagonals also matched the closed formula.")


if __name__ == "__main__":
    main()
