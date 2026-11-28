"""Exact Cartier and finite-chain certificates for residues of OEIS A186997."""
import argparse
from collections import deque
from fractions import Fraction
from math import comb, gcd
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent
CASES = ((3, 1), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1))


def canonical(terms, modulus):
    return tuple(sorted((i, j, v % modulus) for (i, j), v in terms.items() if v % modulus))


def multiply(left, right, modulus):
    terms = {}
    for a, b, v in left:
        for c, d, w in right:
            key = a+c, b+d
            terms[key] = terms.get(key, 0) + v*w
    return canonical(terms, modulus)


def power(poly, exponent, modulus):
    out = ((0, 0, 1),)
    for _ in range(exponent):
        out = multiply(out, poly, modulus)
    return out


def equation(modulus):
    # The numerator includes Q to restore the constant 1 of the original series.
    q = {(0, 0): 1}
    num = {(0, 1): 1}
    for j in range(4):
        q[1, j] = -comb(3, j)
    for j in range(5):
        q[2, j+1] = -comb(4, j)
    for j in range(3):
        num[1, j+2] = -3*comb(2, j)
    for j in range(4):
        num[2, j+3] = -4*comb(3, j)
    for k, value in q.items():
        num[k] = num.get(k, 0) + value
    return canonical(num, modulus), canonical(q, modulus)


def automaton(p, alpha):
    modulus = p**alpha
    m = modulus//p
    num, q = equation(modulus)
    initial = multiply(num, power(q, m-1, modulus), modulus)
    multiplier = power(q, (p-1)*m, modulus)
    ids = {initial: 0}
    numerators = [initial]
    rows = []
    for a in numerators:
        product = multiply(a, multiplier, modulus)
        children = []
        for d in range(p):
            b = tuple((i//p, j//p, v) for i, j, v in product if i % p == d and j % p == d)
            if b not in ids:
                ids[b] = len(ids)
                numerators.append(b)
            children.append(ids[b])
        output = next((v for i, j, v in a if i == j == 0), 0)
        rows.append([output, children])
    return rows


def closed_classes(rows):
    reach = []
    for state in range(len(rows)):
        seen = {state}
        pending = [state]
        while pending:
            for child in rows[pending.pop()][1]:
                if child not in seen:
                    seen.add(child)
                    pending.append(child)
        reach.append(seen)
    closed = {tuple(sorted(s)) for s in reach if all(reach[j] == s for j in s)}
    assert all(any(set(group) <= r for group in closed) for r in reach)
    return sorted(closed)


def harmonic(rows, classes, p, modulus):
    n = len(rows)
    assigned = {}
    for group in classes:
        labels = {gcd(rows[i][0], modulus) for i in group}
        assert len(labels) == 1, "mixed gcd values in a closed class"
        assigned.update(dict.fromkeys(group, labels.pop()))
    labels = sorted(set(assigned.values()))
    trans = [i for i in range(n) if i not in assigned]
    index = {i: j for j, i in enumerate(trans)}
    width = len(trans)
    # Solve all absorbing boundary problems at once over Q.
    if len(labels) == 1:
        weights = [[Fraction(1)] for _ in rows]
    else:
        mat = [[Fraction(0) for _ in range(width+len(labels))] for _ in trans]
        for i in trans:
            row = mat[index[i]]
            row[index[i]] += p
            for j in rows[i][1]:
                if j in assigned:
                    row[width+labels.index(assigned[j])] += 1
                else:
                    row[index[j]] -= 1
        for k in range(width):
            pivot = next(i for i in range(k, width) if mat[i][k])
            mat[k], mat[pivot] = mat[pivot], mat[k]
            z = mat[k][k]
            mat[k] = [x/z for x in mat[k]]
            for i in range(width):
                if i != k and (b := mat[i][k]):
                    mat[i] = [x-b*y for x,y in zip(mat[i], mat[k])]
        weights = [([Fraction(k == assigned[i]) for k in labels]
                    if i in assigned else mat[index[i]][width:]) for i in range(n)]
    for i, (_, children) in enumerate(rows):
        assert all(0 <= x <= 1 for x in weights[i]) and sum(weights[i]) == 1
        assert [p*x for x in weights[i]] == [sum(weights[j][k] for j in children)
                                             for k in range(len(labels))]
    return labels, weights


def scalar_permutation(rows, group, scalar, modulus):
    """Find a permutation commuting with every digit and scaling all outputs."""
    root = group[0]
    for image in group:
        perm = {root: image}
        queue = deque([root])
        ok = True
        while queue and ok:
            s = queue.popleft()
            t = perm[s]
            if rows[t][0] != scalar*rows[s][0] % modulus:
                ok = False
                break
            for x, y in zip(rows[s][1], rows[t][1]):
                if x not in perm:
                    perm[x] = y
                    queue.append(x)
                elif perm[x] != y:
                    ok = False
                    break
        if ok and set(perm.values()) == set(group):
            return [perm[i] for i in group]
    raise ValueError(f"No scalar action found for {scalar} on class {group}")


def source_terms(maximum):
    a, square, cube, fourth = [1], [1], [1], [1]
    for n in range(1, maximum+1):
        a.append(cube[n-1] + (fourth[n-2] if n >= 2 else 0))
        square.append(sum(a[i]*a[n-i] for i in range(n+1)))
        cube.append(sum(a[i]*square[n-i] for i in range(n+1)))
        fourth.append(sum(square[i]*square[n-i] for i in range(n+1)))
    return a


def infer(p, rows, n):
    state = 0
    while n:
        n, d = divmod(n, p)
        state = rows[state][1][d]
    return rows[state][0]


def certificate(p, alpha, terms):
    q = p**alpha
    rows = automaton(p, alpha)
    assert all(infer(p, rows, i) == a % q for i,a in enumerate(terms))
    assert all(rows[ds[0]][0] == c for c,ds in rows)
    classes = closed_classes(rows)
    labels, weights = harmonic(rows, classes, p, q)
    actions = []
    for group in classes:
        assert any(i in rows[i][1] for i in group), "expected an aperiodic terminal class"
        actions.append({str(u): scalar_permutation(rows, group, u, q)
                        for u in range(1,q) if gcd(u,q) == 1})
    # Certificate rows record [output, transitions in digit order, first
    # hitting probabilities in gcd-label order]. The last field is exact.
    print(f"mod {q}: {len(rows)} states, {list(map(len,classes))} terminal class sizes; "
          f"gcd densities " + ", ".join(f"{g}: {w}" for g,w in zip(labels,weights[0])))
    return dict(prime=p, exponent=alpha, gcd_labels=labels, closed_classes=classes,
                scalar_actions=actions,
                rows=[[c, ds, list(map(str, w))] for (c,ds), w in zip(rows, weights)])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate the checked certificate")
    args = parser.parse_args()
    terms = source_terms(400)
    records = [certificate(p, alpha, terms) for p, alpha in CASES]
    encoded = json.dumps(records, separators=(",", ":")) + "\n"
    output = ROOT/"cartier-certificate.json"
    if args.write:
        output.write_text(encoded)
    else:
        assert output.read_text() == encoded, "regenerated certificate differs from the archived certificate"
    print("PASS | all transitions, exact harmonic equations, and terminal scalar permutations; direct recurrence through degree 400.")


if __name__ == "__main__":
    main()
