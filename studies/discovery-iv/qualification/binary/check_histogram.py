"""Count A186997 valuations from the original integer power-series equation."""

from collections import Counter
from math import comb


def coefficients(limit):
    # a is determined one term at a time by A = 1 + x A^3 + x² A^4.
    a, square, cube, fourth = [], [], [], []
    for n in range(limit + 1):
        a.append(1 if n == 0 else cube[n - 1] + (fourth[n - 2] if n >= 2 else 0))
        square.append(sum(a[i] * a[n - i] for i in range(n + 1)))
        cube.append(sum(a[i] * square[n - i] for i in range(n + 1)))
        fourth.append(sum(square[i] * square[n - i] for i in range(n + 1)))
    return a


def order(value):
    assert value > 0
    return (value & -value).bit_length() - 1


def main():
    maximum_m = 7
    limit = 2 ** (maximum_m + 2)
    a = coefficients(limit)
    orders = [order(value) for value in a]
    print(f"Computed {len(a)} coefficients directly from A = 1 + x A^3 + x^2 A^4.")
    print("Initial coefficients:", a[:8])
    for m in range(maximum_m + 1):
        width = 2**m
        odd = Counter(orders[2 * (width + j) - 1] for j in range(width))
        even = Counter(orders[2 * (width + j + 1)] for j in range(width))
        even_prefix = Counter(orders[2 * (j + 1)] for j in range(width))
        assert odd == {r: comb(m, r) for r in range(m + 1)}
        assert even == {r + 3: comb(m, r) for r in range(m + 1)}
        assert even_prefix == {r + 2: comb(m, r) for r in range(m + 1)}
        print(f"m={m}, indices {2*width-1}..{4*width-3} (odd),"
              f" {2*width+2}..{4*width} (even), counts"
              f" {tuple(odd[r] for r in range(m+1))}")
    for h in range(1, limit // 2):
        assert orders[2 * h + 2] == orders[2 * h - 1] + 3
    print("All three histogram families and all available paired orders agree.")


if __name__ == "__main__":
    main()
