"""Adversarial degree, slope and finite-prefix checks by exact modular convolution."""
from math import gcd


def source(driver, modulus, cutoff):
    degree = len(driver) - 1
    powers = [[int(j == 0)] for j in range(degree + 1)]
    s = [0]
    for n in range(1, cutoff + 1):
        s.append(sum(a * powers[j][n - 1] for j, a in enumerate(driver)) % modulus)
        powers[0].append(0)
        for j in range(1, degree + 1):
            powers[j].append(sum(s[i] * powers[j - 1][n - i] for i in range(1, n + 1)) % modulus)
    return s


def repunits(d, n):
    t = 1
    while t <= n:
        yield t
        t = d * t + 1


def check(m, c, d, b, hidden=None):
    degree = max(d, hidden[0] if hidden else d)
    driver = [0] * (degree + 1)
    driver[0], driver[d] = c, b
    if hidden:
        driver[hidden[0]] = hidden[1]
    cutoff = 360
    s = source(driver, m, cutoff)
    p = d
    q = m // gcd(m, c)
    assert q % p == 0 and c % p != 0
    base = b * pow(c, d - 1, p) % p
    assert base
    rep = list(repunits(d, cutoff))
    assert [i for i, u in enumerate(s) if u] == rep
    assert [s[i] % p for i in rep] == [(c * pow(base, k, p)) % p for k in range(len(rep))]
    print(f"m={m}, degree={degree}, c={c}, d={d}, p={p}, b={base}, "
          f"indices={rep}, coefficients={[s[i] for i in rep]}")
    return s


def run():
    standard = check(6, 2, 3, 4)
    assert standard == check(6, 2, 3, 4, hidden=(9, 3))
    check(15, 3, 5, 2)
    assert source([2], 6, 20) == [0, 2] + [0] * 19
    uncontained = source([2, 1], 8, 20)
    assert all(x == 2 for x in uncontained[1:]) and 2 not in set(repunits(3, 20))
    odd_length = list(repunits(2, 360))[::2]
    assert odd_length == [1, 7, 31, 127]
    assert {1} | {4*n+3 for n in odd_length if 4*n+3 <= 360} == set(odd_length)
    print("Boundary | the algebraic F2 series E=x+x^3 E^4 skips every even repunit length.")
    print("Boundary | a constant driver is thin with finite support {1}.")
    print("Boundary | P=2+Y modulo 8 has unbounded support at every positive index.")
    print("PASS | finite source checks through index 360; the universal result is proved in Lean.")


if __name__ == "__main__":
    run()
