"""Small independent coefficient checks. The proved bound is intentionally not enumerated."""


def multiply(a, b, modulus):
    return [sum(a[i] * b[n-i] for i in range(n+1)) % modulus for n in range(len(a))]


def source(modulus, driver, degrees):
    # Each iteration fixes one additional coefficient for S=xP(S).
    s = [0] * (degrees+1)
    for _ in range(degrees):
        v = [0] * len(s)
        for c in reversed(driver):
            v = multiply(v, s, modulus)
            v[0] = (v[0]+c) % modulus
        s = [0, *v[:-1]]
    return s


def repunits(radix, maximum):
    n = 1
    while n <= maximum:
        yield n
        n = radix*n+1


N = 30
binary = set(repunits(2, N))
ternary = set(repunits(3, N))
for label, m, p, expected in (
    ("binary", 2, [1,0,1], binary),
    ("two primary components", 6, [1,0,3,4], binary | ternary),
    ("finite arbitrary slope", 8, [2,2,1], {1,2,3}),
):
    s = source(m, p, N)
    support = {n for n, c in enumerate(s) if c}
    print(label, sorted(support))
    assert support == expected
print("Binary example: b=3, H=65536, B=2^524288, pure prefix endpoint 2^524289+1.")
