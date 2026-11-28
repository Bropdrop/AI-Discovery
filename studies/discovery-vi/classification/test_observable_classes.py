"""Exhaustive small-ring checks. Run directly with Python 3.12."""

from collections import Counter
from itertools import product
from math import gcd

if __package__:
    from . import observable_classes as classes
else:
    import observable_classes as classes


def words(modulus, degree):
    """Build the finite set independently, then order using Python's tuple comparison."""
    distinct = set()
    for entries in product(range(modulus), repeat=degree + 1):
        length = max((j + 1 for j, v in enumerate(entries) if v), default=0)
        distinct.add(entries[:length])
    return sorted(distinct, key=lambda w: (len(w), w))


def cauchy(source, modulus, end):
    """Compute coefficients of S and S^j from ordinary Cauchy products."""
    powers = [[1], [0]] + [[0] for _ in source[2:]]
    for n in range(1, end + 1):
        powers[1].append(
            sum(c * powers[j][n - 1] for j, c in enumerate(source)) % modulus
        )
        powers[0].append(0)
        for j in range(2, len(source)):
            powers[j].append(
                sum(powers[1][i] * powers[j - 1][n - i] for i in range(1, n + 1))
                % modulus
            )
    return tuple(powers[1])


def linear_support(source, modulus):
    """The residue orbit of c, cb, cb²,... is zero forever or recurs without zero."""
    c, b = (source + (0, 0))[:2]
    seen = set()
    while c:
        if c in seen:
            return "infinite"
        seen.add(c)
        c = c * b % modulus
    return len(seen)


def bounded_repunit(source, modulus, d):
    """Independent bounded-degree theorem for the target bases 2 and 3 used here."""
    assert d in (2, 3) and len(source) <= d + 1
    a = source + (0,) * (d + 1 - len(source))
    c = a[0]
    q = modulus // gcd(c, modulus)
    w = a[d] * c ** (d - 1)
    return (
        q % d == 0
        and w % d != 0
        and w * w % (q // d) == 0
        and all(a[j] * c**j % modulus == 0 for j in range(1, d))
    )


def test_canonical_representatives():
    counts = Counter()
    for modulus, degree in [(m, 2) for m in range(1, 13)] + [
        (m, 3) for m in (2, 3, 4, 6)
    ]:
        first = {}
        for source in words(modulus, degree):
            # For bounded degree, equality through degree+1 decides full value equality.
            key = cauchy(source, modulus, degree + 1)
            expected = first.setdefault(key, source)
            assert classes.canonical_values(source, modulus) == expected
            counts["value_cases"] += 1

    for p, e in [(2, 1), (3, 1), (2, 2), (5, 1), (7, 1), (2, 3), (3, 2)]:
        modulus = p**e
        first = {}
        for source in words(modulus, 1):
            expected = first.setdefault(linear_support(source, modulus), source)
            assert classes.canonical_primary_support(source, p, e) == expected
            counts["exact_linear_support_cases"] += 1

    for p, e, degree in [(2, 1, 5), (3, 1, 2), (2, 2, 2)]:
        modulus = p**e
        first = {}
        for source in words(modulus, degree):
            key = tuple(v != 0 for v in cauchy(source, modulus, 45))
            expected = first.setdefault(key, source)
            assert classes.canonical_primary_support(source, p, e) == expected
            if modulus == 2:
                assert classes.canonical_values(source, modulus) == expected
            counts["nonlinear_support_prefix_comparisons"] += 1

    for d, moduli in [(2, range(2, 9)), (3, (2, 3, 4, 6))]:
        for modulus in moduli:
            catalog = words(modulus, d)
            least = next((w for w in catalog if bounded_repunit(w, modulus, d)), None)
            for source in catalog:
                member = bounded_repunit(source, modulus, d)
                actual = classes.canonical_repunit_support(source, modulus, d)
                assert actual == (least if member else None), (
                    source,
                    modulus,
                    d,
                    actual,
                )
                counts["bounded_repunit_cases"] += 1
                counts["bounded_repunit_members"] += int(member)

    # These drivers distinguish nonzero amplitudes, slopes and high CRT terms.
    assert classes.canonical_primary_support((1, 0, 0, 2), 3, 1) == (1, 0, 0, 1)
    assert classes.canonical_values((1, 0, 0, 2), 3) == (1, 0, 0, 2)
    assert classes.canonical_repunit_support((3, 0, 1), 6, 2) == (1, 0, 3)
    assert classes.canonical_repunit_support(
        (1, 0, 0, -4) + (0,) * 8 + (-6, 0), 12, 3
    ) == (1, 0, 0, 2)
    assert (
        classes.canonical_repunit_support((1, 0, 0, -4) + (0,) * 7 + (-6, 0), 12, 3)
        is None
    )
    assert classes.canonical_primary_support((0, -3, 11), 2, 3) == ()
    assert classes.canonical_values((2, 5, 7, 3, 4), 8) == (2, 1, 1)
    assert classes.canonical_values((-6, -3, -1, 3, 4, 0), 8) == (2, 1, 1)
    assert (
        classes.canonical_values((3, -1) + (1,) * 10000, 3**12)
        == (3, 3**11 - 1) + (1,) * 10
    )
    assert classes.canonical_values([0, 5, 7], 1) == ()
    assert classes.canonical_repunit_support([], 10, 3) is None
    counts["boundary_cases"] = 11

    failures = [
        (classes.canonical_values, ((), 0)),
        (classes.canonical_primary_support, ((), 4, 1)),
        (classes.canonical_primary_support, ((), 3, 0)),
        (classes.canonical_repunit_support, ((0,), 1, 2)),
        (classes.canonical_repunit_support, ((0,), 2, 1)),
    ]
    for method, args in failures:
        try:
            method(*args)
        except ValueError:
            counts["invalid_parameter_cases"] += 1
        else:
            raise AssertionError((method.__name__, args))
    for name, count in sorted(counts.items()):
        print(f"{name}: {count}")
    print("PASS")


if __name__ == "__main__":
    test_canonical_representatives()
