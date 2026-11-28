"""Compare both OEIS b-files to the defining products and the proved mod-16 formulas."""

from fractions import Fraction
from hashlib import sha256
from math import comb
from pathlib import Path

SOURCES = Path(__file__).resolve().parent.parent / "sources"
FINGERPRINTS = {
    "268300": "2bca6045891505da9d35897ff1807058e6b285f72df14194b139f2cf1d385c68",
    "268301": "51eafba863c220a5f5388070be876c7f78b48935723bf14a6f1090f2b98b258f",
}


def source_terms(sequence_id):
    path = SOURCES / f"b{sequence_id}.txt"
    data = path.read_bytes()
    if sha256(data).hexdigest() != FINGERPRINTS[sequence_id]:
        raise ValueError(f"unexpected b-file fingerprint for A{sequence_id}")
    rows = [(int(i), int(a)) for i, a in (s.split() for s in data.splitlines())]
    if [n for n, _ in rows] != list(range(301)):
        raise ValueError(f"expected consecutive indices 0 through 300 for A{sequence_id}")
    return [a for _, a in rows]


def multiply(left, right):
    return [sum(left[i] * right[n - i] for i in range(n + 1)) for n in range(len(left))]


def factor(unit, shift, scale):
    coefficients = [0] * len(unit)
    coefficients[0] = 1
    for i in range(len(unit) - shift):
        coefficients[i + shift] -= scale * unit[i]
    return coefficients


def check_product(direct, reciprocal, degree):
    direct, reciprocal = direct[:degree + 1], reciprocal[:degree + 1]
    one = [1] + [0] * degree
    value = one
    for n in range(1, degree + 2):
        value = multiply(value, factor(one, n, 4**n))
        value = multiply(value, factor(reciprocal, n, 2**(2*n - 1)))
        value = multiply(value, factor(direct, n - 1, 2**(2*n - 1)))
    if value != [-1] + [0] * degree:
        raise ValueError("normalized product differs from -1")


def check_unscaled_products(first, second, degree):
    unscaled_u = [Fraction(2*f, 4**n) for n, f in enumerate(first[:degree+1])]
    unscaled_v = [Fraction(0)] + [
        Fraction(g, 2*4**n) for n, g in enumerate(second[:degree])
    ]
    one = [1] + [0] * degree
    for k in range(-4, 5):
        result = one
        for m in range(degree + 1):
            result = multiply(result, factor(unscaled_u, m, -k))
            result = multiply(result, factor(unscaled_v, m, -k))
            result = multiply(result, factor(one, m + 1, 1))
        if any(c.denominator != 1 for c in result):
            raise ValueError(f"unscaled product has a fractional coefficient for k={k}")
        if k == -1 and result != [-1] + [0] * degree:
            raise ValueError("unscaled source product differs from -1")


def main():
    first, second = (source_terms(sequence_id) for sequence_id in FINGERPRINTS)
    if multiply(first, second) != [1] + [0] * (len(first) - 1):
        raise ValueError("normalized series fail reciprocity")
    check_product(first, second, 32)
    check_unscaled_products(first, second, 16)
    for n in range(1, len(first)):
        if (first[n] + second[n - 1]) % 4**n:
            raise ValueError(f"unscaled symmetric sum fails even integrality at {n}")

    cat = [comb(2*n, n) // (n + 1) for n in range(len(first))]
    inv_cat = [1] + [-c for c in cat[:-1]]
    for n, (f, g) in enumerate(zip(first, second)):
        expected_g = cat[n] + (8 * cat[n - 1] if n else 0)
        expected_f = inv_cat[n] - (8 * inv_cat[n - 1] if n else 0)
        if (f - expected_f) % 16 or (g - expected_g) % 16:
            raise ValueError(f"modulo-16 formulas fail at index {n}")
        first_odd = (n == 0 or n & (n - 1) == 0)
        second_odd = (n + 1) & n == 0
        if bool(f % 2) != first_odd or bool(g % 2) != second_odd:
            raise ValueError(f"parity support fails at index {n}")

    print("Published b-files verified at all 301 indices, 0 through 300.")
    print("Reciprocity and both parity and modulo-16 formulas hold through degree 300.")
    print("The 4^n cross-congruence holds for each of the 300 positive b-file indices.")
    if first[2] + second[1] != 7 * 4**2:
        raise ValueError("expected exact sharpness witness at n=2")
    print("At n=2 the quotient is 7, so no uniform additional factor of two is possible.")
    print("Unscaled k-products integral through degree 16 for each k=-4,...,4.")
    print("The common normalized Euler product equals -1 through degree 32 in Z[[x]].")


if __name__ == "__main__":
    main()
