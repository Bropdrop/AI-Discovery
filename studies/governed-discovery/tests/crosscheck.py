"""Reproducible attempts to falsify the residue claims, using only Python 3."""
from math import comb, gcd
from pathlib import Path
from random import Random

ROOT = Path(__file__).resolve().parents[1]
RNG = Random(368635)


def source(n, prefix=True):
    suffix = "-prefix" if prefix else ""
    lines = (ROOT / "sources" / f"b{n}{suffix}.txt").read_text().splitlines()
    return {int(a): int(b) for line in lines if line.strip() and not line.lstrip().startswith("#")
            for a, b in [line.split()]}


def convolution(a, b, length, mod=0):
    c = [0] * length
    for i, ai in enumerate(a[:length]):
        for j, bj in enumerate(b[:length-i]):
            c[i+j] += ai * bj
    return [v % mod for v in c] if mod else c


def power(a, exponent, length, mod=0):
    result = [1]
    while exponent:
        if exponent % 2:
            result = convolution(result, a, length, mod)
        exponent //= 2
        if exponent:
            a = convolution(a, a, length, mod)
    return result + [0] * (length - len(result))


def indices(q, count):
    v = 0
    out = set()
    while v < count:
        out.add(v)
        v = q * v + 1
    return out


def family(t, count):
    a = [1]
    for n in range(count-1):
        a.append((t if n % 2 else 1) * sum(a[i] * a[n-i] for i in range(n+1)))
    return a


def hanna():
    width = 81
    data = {t: family(t, width) for t in range(-8, 9)}
    cat = [comb(2*n, n)//(n+1) for n in range(width)]
    assert data[1] == cat
    for identifier, t in [("368633", 3), ("368634", 2), ("368635", 5)]:
        known = source(identifier)
        assert all(data[t][n] == a for n, a in known.items() if n < width)
    for s, a in data.items():
        assert {n for n, v in enumerate(a) if v % 2} == indices(2, width)
        for t, b in data.items():
            assert gcd(*(x-y for x, y in zip(a, b))) == 2*abs(s-t)
        for m in range((width-1)//2):
            assert (a[2*m+1] - cat[m] - (4*s if m == 1 else 0)) % 8 == 0
            if m >= 2:
                assert (a[2*m]-6*s*cat[m-1]) % 8 == 0
    assert (data[3][2]-data[5][2]) % 8 != 0
    assert (data[2][2]-data[5][2]) % 4 != 0
    assert (data[1][5]-cat[2]) % 16 != 0
    print("Hanna family: 17 integer parameters, all 289 ordered pairs, indices 0 through 80.")
    print("Sharpness witnesses: a_3(2)=6, a_2(2)=4, a_5(2)=10; Catalan(5)-Catalan(2)=40.")


def lift_tests():
    count = 22
    for p in [2,3,5,7]:
        for q in [p, p*p]:
            expected = indices(q,count)
            for run in range(10):
                error = [RNG.randint(-7,7) for _ in range(count)]
                b = [1+p*error[0]]
                for n in range(count-1):
                    b.append(power(b,q,n+1)[n]+p*error[n+1])
                assert [x % p for x in b] == [int(i in expected) for i in range(count)]
                b = [p*RNG.randint(-8,8)+int(i in expected) for i in range(count)]
                pred = [1]+power(b,q,count-1)
                assert all((x-y)%p == 0 for x,y in zip(b,pred))
                n = run % count
                b[n] += 1
                pred = [1]+power(b,q,count-1)
                assert (b[n]-pred[n])%p == 1
    assert comb(4,2)%4 == 2                      # (1+x)^4 in characteristic four
    assert 2%3 != 1 and 2%3 != 0                # residues need specified values
    assert indices(1,8) == set(range(8))         # unit dilation
    print("Integer lifts: 80 prescribed errors and 80 converse tests, four primes, both arities p and p².")
    print("Falsifiers: (1+x)^4 has x² coefficient 2 mod 4; nonzero need not mean one mod 3.")


def extra_sources():
    for ident in ["222013","222014"]:
        vals=source(ident)
        assert all((v%2)==int(n in indices(2,max(vals)+1)) for n,v in vals.items())
    vals=source("397588")
    assert all((v%2)==int(n>0 and (n & (n-1)) == 0) for n,v in vals.items())
    f,g=(source(i,False) for i in ["268300","268301"])
    N=min(max(f),max(g))
    c=[comb(2*n,n)//(n+1) for n in range(N+1)]
    for n in range(N+1):
        assert sum(f[j]*g[n-j] for j in range(n+1)) == int(n==0)
        assert (g[n]-c[n]-(8*c[n-1] if n else 0)) % 16 == 0
        predicted = (1 if n == 0 else -c[n-1]) - (0 if n == 0 else 8 if n == 1 else -8*c[n-2])
        assert (f[n]-predicted)%16 == 0
    print(f"Additional OEIS tables: factorial and derivative parities; A268300/A268301 inverses and mod-16 residues through {N}.")


if __name__ == "__main__":
    hanna()
    lift_tests()
    extra_sources()
