"""Finite tests in the original rings for the all-slopes polynomial criterion."""
from itertools import product
from math import gcd


def criterion(m, polynomial):
    d, c = len(polynomial) - 1, polynomial[0]
    q, w = m // gcd(m, c), polynomial[d] * c ** (d - 1)
    if q == 1 or any(polynomial[j] * c**j % m for j in range(1, d)):
        return False
    for p in range(2, q + 1):
        if any(p % k == 0 for k in range(2, p)) or q % p or w % p == 0 or w*w % (q//p):
            continue
        n = d
        while n % p == 0:
            n //= p
        if n == 1:
            return True
    return False


def observed(m, polynomial, limit):
    d, c = len(polynomial) - 1, polynomial[0]
    powers = [[0] * (limit + 1) for _ in range(d + 1)]
    for n in range(1, limit + 1):
        t = (c if n == 1 else 0) + sum(polynomial[j] * powers[j][n-1] for j in range(1, d+1))
        powers[1][n] = t % m
        for j in range(2, d+1):
            powers[j][n] = sum(powers[j-1][k] * powers[1][n-k] for k in range(1, n)) % m
    return tuple(i for i, t in enumerate(powers[1]) if t)


def main():
    limit = 40
    proven_true = witnessed_false = unresolved = total = 0
    for m, d in ((2,2), (3,2), (4,2), (5,2), (6,2), (7,2), (8,2), (9,2),
                 (2,3), (3,3), (4,3), (5,3), (6,3)):
        wanted = []
        r = 1
        while r <= limit:
            wanted.append(r)
            r = d * r + 1
        for poly in product(range(m), repeat=d+1):
            total += 1
            agrees = observed(m, poly, limit) == tuple(wanted)
            if criterion(m, poly):
                assert agrees, (m, poly)
                proven_true += 1
            elif not agrees:
                witnessed_false += 1
            else:
                unresolved += 1
    print(f"Exhaustive finite grid of {total} source-polynomial coefficient vectors.")
    print(f"{proven_true} satisfied the criterion and matched the predicted support through degree {limit}.")
    print(f"{witnessed_false} failed the criterion and exhibited a mismatch by degree {limit}.")
    print(f"{unresolved} failed the criterion with no witness within the degree cutoff.")


if __name__ == "__main__":
    main()
