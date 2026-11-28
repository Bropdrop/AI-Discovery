"""Independent mathematical oracles and black-box checks for the repunit decision procedure."""

import argparse
import importlib.util
import json
import subprocess
import sys
from collections import Counter, defaultdict
from datetime import UTC
from functools import cache, lru_cache
from hashlib import sha256
from itertools import product
from math import gcd, isqrt
from pathlib import Path
from random import Random
from time import perf_counter


def check(condition, **data):
    if not condition:
        raise AssertionError(data)


@cache
def factors(n):
    out = []
    for p in range(2, isqrt(n) + 2):
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        if e:
            out.append((p, e))
    if n > 1:
        out.append((n, 1))
    return tuple(out)


def rep(n, d):
    # Use the geometric progression in the exponent, never base-d digit strings.
    z = 1
    while z < n:
        z = d * z + 1
    return n > 0 and z == n


def integer_cauchy(P, N):
    """Construct over the integers first. No coefficient extraction by division."""
    s = [0]
    pows = [[1], s] + [[0] for _ in range(2, len(P))]
    for n in range(1, N + 1):
        s.append(sum(c * pows[j][n - 1] for j, c in enumerate(P)))
        pows[0].append(0)
        for j in range(2, len(P)):
            pows[j].append(sum(s[i] * pows[j - 1][n - i] for i in range(1, n - j + 2)))
    return s


@lru_cache(maxsize=50000)
def small_power(P, exponent, m):
    poly = [1]
    terms = [(i, c % m) for i, c in enumerate(P) if c % m]
    if exponent and not terms:
        return ()
    for _ in range(exponent):
        new = [0] * (len(poly) + terms[-1][0])
        for i, a in enumerate(poly):
            if a:
                for j, c in terms:
                    new[i + j] = (new[i + j] + a * c) % m
        poly = new
    return tuple((i, c) for i, c in enumerate(poly) if c)


def power_at(P, e, k, p, a):
    """Univariate digit/carry coefficient, efficient even at enormous k."""
    if k < 0:
        return 0
    m = p**a
    M = m // p
    high, low = divmod(e, M)
    carry = {0: 1}
    first = True
    while high or first:
        high, digit = divmod(high, p)
        positions = small_power(P, M * digit + (low if first else 0), m)
        first = False
        k, needed = divmod(k, p)
        new = defaultdict(int)
        for initial, value in carry.items():
            for j, c in positions:
                quotient, residue = divmod(initial + j, p)
                if residue == needed:
                    new[quotient] = (new[quotient] + value * c) % m
        carry = {i: v for i, v in new.items() if v}
        if not carry:
            return 0
    return carry.get(k, 0)


@lru_cache(maxsize=100000)
def coefficient(P, n, p, a):
    if n == 0:
        return 0
    # [x^n]S=[z^(n-1)]P^n-[z^(n-2)]P'P^(n-1).
    m = p**a
    raw = power_at(P, n, n - 1, p, a)
    for j, c in enumerate(P[1:], 1):
        if j * c % m:
            raw -= j * c * power_at(P, n - 1, n - 1 - j, p, a)
    return raw % m


def bounded_rhs(P, m, d):
    c = P[0] if P else 0
    q = m // gcd(m, c)
    if q == 1:
        return False
    a = lambda j: P[j] if j < len(P) else 0
    if any((a(j) * pow(c, j, m)) % m for j in range(1, d)):
        return False
    primes = factors(d)
    if len(primes) != 1:
        return False
    p, _ = primes[0]
    w = a(d) * pow(c, d - 1, q)
    return q % p == 0 and w % p != 0 and w * w % (q // p) == 0


class Run:
    def __init__(self, api):
        self.api = api
        self.count = Counter()
        self.by_reason = Counter()
        self.max_index = 0
        self.max_pump_index = 0
        self.max_states = 0
        self.maximum_product = 0

    def certificate(self, P, m, d, z):
        if "product_states_visited" in z:
            self.maximum_product = max(
                self.maximum_product, z["product_states_visited"]
            )
        for component, t in z["components"].items():
            self.max_states = max(self.max_states, t["states"])
            if "finite_support" in t:
                p, a = factors(int(component))[0]
                vals = t["finite_support"]
                check(vals == sorted(set(vals)), P=P, component=component, vals=vals)
                low_used = {n for n in vals if n <= 48}
                low_actual = {n for n in range(49) if coefficient(P, n, p, a)}
                check(low_used == low_actual, P=P, component=component)
                self.count["finite_component_low_indices_checked"] += 49
                for n in vals:
                    check(
                        rep(n, d) and coefficient(P, n, p, a) != 0,
                        P=P,
                        m=m,
                        d=d,
                        n=n,
                        listed=component,
                    )
                    self.count["finite_component_indices_verified"] += 1
        if z["equals"]:
            self.count["true_verdicts"] += 1
            return
        self.count["negative_witnesses_verified"] += 1
        self.by_reason[z.get("reason", "balanced product mismatch")] += 1
        w = z["witness"]
        n = w["index"]
        self.max_index = max(self.max_index, n)
        tv = rep(n, d)
        nz = any(coefficient(P, n, p, a) for p, a in factors(m))
        check(nz != tv, P=P, m=m, d=d, n=n, result=z, observed=nz)
        if "target_nonzero" in w:
            check(w["target_nonzero"] == tv, P=P, m=m, d=d, n=n)
        if "component" in z:
            p, a = factors(z["component"])[0]
            check(
                w["component_residue"] == coefficient(P, n, p, a) != 0,
                P=P,
                m=m,
                d=d,
                n=n,
            )
            if "pump_indices" in w:
                x, y, b = w["pump_indices"]
                L = w["pump_length"]
                self.max_pump_index = max(self.max_pump_index, b)
                check(
                    x < y < b and b - y == p**L * (y - x) and n in (x, y, b) and L > 0,
                    P=P,
                    cert=w,
                )
                for k in (x, y, b):
                    check(coefficient(P, k, p, a) != 0, P=P, m=m, d=d, k=k, cert=w)
                self.count["complete_pump_triples_verified"] += 1

    def decide(self, P, m, d, expected=None):
        z = self.api.decide(P, m, d)
        if expected is not None:
            check(z["equals"] == expected, P=P, m=m, d=d, z=z, expected=expected)
        self.certificate(P, m, d, z)
        return z

    def automata_grid(self):
        for p, a in [(2, 1), (3, 1), (2, 2), (5, 1), (7, 1), (2, 3), (3, 2)]:
            m = p**a
            for residues in product(range(m), repeat=3):
                P = tuple(x if 2 * x <= m else x - m for x in residues)
                A = self.api.coefficient_automaton(P, p, a)
                N = 48
                exact = integer_cauchy(P, N)
                for n, v in enumerate(exact):
                    oracle = (
                        coefficient(P, n, p, a) if n < 7 or n in (17, 35, 48) else v % m
                    )
                    got = A.coefficient(n)
                    check(
                        got == v % m == oracle,
                        P=P,
                        m=m,
                        n=n,
                        got=got,
                        exact=v,
                        oracle=oracle,
                    )
                self.count["automata_grid"] += 1
                self.count["exact_integer_coefficients"] += N + 1
                self.count["Lagrange_Cauchy_cross_checks"] += 10
                for state in range(len(A.outputs)):
                    check(
                        A.outputs[state] == A.outputs[A.transitions[state][0]],
                        P=P,
                        m=m,
                        state=state,
                    )
                self.count["padding_state_checks"] += len(A.outputs)
                self.max_states = max(self.max_states, len(A.outputs))

    def decision_grid(self):
        for degree, moduli, targets in [
            (2, range(2, 8), (2, 3, 4, 6, 8)),
            (2, (8, 9, 10, 12), (2, 3, 6)),
            (3, range(2, 6), (3, 4, 5)),
            (4, range(2, 4), (4, 6)),
        ]:
            for m in moduli:
                for residues in product(range(m), repeat=degree + 1):
                    P = tuple(x if 2 * x <= m else x - m for x in residues)
                    for d in targets:
                        expected = bounded_rhs(P, m, d)
                        z = self.decide(P, m, d, expected)
                        self.count["bounded_grid_decisions"] += 1
                        self.count[
                            "bounded_grid_true" if expected else "bounded_grid_false"
                        ] += 1
                        if z["equals"]:
                            s = integer_cauchy(P, 72)
                            for n, v in enumerate(s):
                                check(bool(v % m) == rep(n, d), P=P, m=m, d=d, n=n, v=v)
                            self.count["true_Cauchy_values"] += len(s)

    def samples(self):
        runs = []
        for seed in [19, 271828, 20261128]:
            rng = Random(seed)
            cases = 0
            auto_states = 0
            start = perf_counter()
            for i in range(18):
                p, a = rng.choice(((2, 1), (3, 1), (2, 2), (2, 3), (3, 2), (5, 1)))
                m = p**a
                degree = rng.choice((3, 4, 5, 6, 7))
                P = tuple(
                    rng.choice((-3, -1, 0, 0, 0, 1, 2, 4)) for _ in range(degree + 1)
                ) + (0,) * (i % 3)
                A = self.api.coefficient_automaton(P, p, a)
                s = integer_cauchy(P, 75)
                for n in list(range(76)) + [
                    p**15 - 1,
                    p**22,
                    p**42 + 1,
                    rng.randrange(1, 2**72),
                ]:
                    want = coefficient(P, n, p, a)
                    check(
                        A.coefficient(n) == want and (n >= len(s) or want == s[n] % m),
                        seed=seed,
                        P=P,
                        m=m,
                        n=n,
                        want=want,
                    )
                self.count["large_random_access_oracle_values"] += 4
                d = rng.choice((2, 3, 4, 6, 8))
                trial = self.decide(
                    P, m, d, bounded_rhs(P, m, d) if len(P) - 1 <= d else None
                )
                if trial["equals"]:
                    check(
                        all(bool(v % m) == rep(j, d) for j, v in enumerate(s)),
                        P=P,
                        m=m,
                        d=d,
                    )
                cases += 1
                auto_states += len(A.outputs)
            runs.append(
                {
                    "seed": seed,
                    "cases": cases,
                    "dfa_states": auto_states,
                    "seconds": round(perf_counter() - start, 3),
                }
            )
        return runs

    def adversarial(self):
        cases = []
        for e in (12, 39, 120):
            P = tuple(
                1 if j == 0 else 8 if j == 3 else 6 if j == e else 0
                for j in range(e + 1)
            )
            cases.append((P, 12, 3, True))
        for e in (11, 38, 119):
            P = tuple(
                1 if j == 0 else 8 if j == 3 else 6 if j == e else 0
                for j in range(e + 1)
            )
            cases.append((P, 12, 3, False))
        # The same mod-12 CRT drivers written with signed/zero high coefficients.
        cases.extend(
            [
                ((1, 0, 0, -4) + (0,) * 8 + (-6, 0, 0), 12, 3, True),
                ((2, 12, 6, 1, 0, 0), 24, 3, True),
                ((1, 0, 3, 4), 6, 2, False),
                ((1, 0, 3, 4), 6, 3, False),
                ((1, 0, 3, 4), 6, 6, False),
                ((), 12, 3, False),
                ((0, -2, 7, 0), 12, 3, False),
                ((1,), 12, 6, False),
                ((0, 0), 2, 2, False),
            ]
        )
        expected_sparse = []
        for P, m, d, expected in cases:
            z = self.decide(P, m, d, expected)
            if len(P) > 15:
                # Each nonzero high term is nilpotent in the mod-4 component; rebuilding
                # powers only up to 16 keeps the separate integer Cauchy check inexpensive.
                s = integer_cauchy(P, 16)
            else:
                s = integer_cauchy(P, 64)
            if expected:
                check(
                    all((v % m != 0) == rep(i, d) for i, v in enumerate(s)),
                    P=P,
                    m=m,
                    d=d,
                )
            if expected:
                for j in [4, 6, 12, 19]:
                    n = (d**j - 1) // (d - 1)
                    for k in (n - 1, n, n + 1):
                        observed = any(coefficient(P, k, p, a) for p, a in factors(m))
                        check(observed == rep(k, d), P=P, m=m, d=d, k=k)
            expected_sparse.append(
                {
                    "degree": len(P) - 1,
                    "m": m,
                    "d": d,
                    "expected": expected,
                    "witness": z.get("witness", {}).get("index"),
                }
            )
        return expected_sparse

    def higher_moduli(self):
        cases = [
            ((1, 0, 1), 2, 4),
            ((1, 0, -1), 3, 3),
            ((1, 5, 0, 0, 5), 5, 2),
            ((1, 7, 0, 0, -7), 7, 2),
            ((1, 0, 1), 5, 2),
        ]
        for P, p, a in cases:
            m = p**a
            A = self.api.coefficient_automaton(P, p, a)
            small = integer_cauchy(P, 96)
            for n in [*range(97), p**25 - 1, p**34 + 1, p**50 + 37]:
                actual = coefficient(P, n, p, a)
                check(A.coefficient(n) == actual, P=P, m=m, n=n)
                if n < len(small):
                    check(small[n] % m == actual, P=P, m=m, n=n)
                self.count["higher_primary_coefficient_checks"] += 1
            self.decide(P, m, 6, bounded_rhs(P, m, 6))
        # The cofactor is kept nonzero only at finitely many repunits when
        # t^2 vanishes modulo that cofactor. Include three distinct prime factors.
        for m, p, t in [
            (30, 2, 15),
            (60, 3, 10),
            (84, 3, 14),
            (360, 5, 24),
            (210, 7, 30),
        ]:
            P = (1,) + (0,) * (p - 1) + (t,)
            for weight, want in [(t, True), (t + 1, False)]:
                Q = P[:-1] + (weight,)
                # Independently recompute expectation: adding one can switch
                # the mod-p component or remove cofactor nilpotence.
                expected = bounded_rhs(Q, m, p)
                check(expected == want, m=m, p=p, weight=weight)
                self.decide(Q, m, p, expected)
                small = integer_cauchy(Q, 96)
                if expected:
                    check(
                        all(bool(x % m) == rep(n, p) for n, x in enumerate(small)),
                        m=m,
                        P=Q,
                    )
                self.count["many_prime_CRT_decisions"] += 1

    def equivalent(self):
        for p, a in ((2, 1), (3, 1), (2, 2)):
            m = p**a
            for P in product(range(m), repeat=2):
                for Q in product(range(m), repeat=2):
                    seen = set()
                    x, y = P[0], Q[0]
                    same_values = True
                    same_support = True
                    while (x, y) not in seen:
                        seen.add((x, y))
                        same_values &= x == y
                        same_support &= bool(x) == bool(y)
                        x = (x * P[1]) % m
                        y = (y * Q[1]) % m
                    for mode, right in ((True, same_values), (False, same_support)):
                        got, n = self.api.equivalent_primary(P, Q, p, a, values=mode)
                        check(got == right, m=m, P=P, Q=Q, values=mode, n=n)
                        if not got:
                            x = coefficient(P, n, p, a)
                            y = coefficient(Q, n, p, a)
                            check(
                                (x != y if mode else bool(x) != bool(y)), P=P, Q=Q, n=n
                            )
                            self.count["equivalence_negative_witnesses"] += 1
                        self.count["equivalence_checks"] += 1

    def fixtures(self):
        def word(n, p):
            w = []
            while n:
                n, r = divmod(n, p)
                w.append(r)
            return tuple(w)

        def finite(p, values):
            prefixes = {()}
            for n in values:
                w = word(n, p)
                prefixes.update(w[:j] for j in range(1, len(w) + 1))
            ordered = sorted(prefixes, key=lambda w: (len(w), w))
            ids = {w: i for i, w in enumerate(ordered)}
            tails = {
                v: len(ids) + i for i, v in enumerate(sorted({0, *values.values()}))
            }
            transitions = []
            outputs = []
            for w in ordered:
                n = sum(v * p**j for j, v in enumerate(w))
                val = values.get(n, 0)
                outputs.append(val)
                transitions.append(
                    [
                        ids.get(w + (r,), tails[val] if r == 0 else tails[0])
                        for r in range(p)
                    ]
                )
            for v, state in tails.items():
                outputs.append(v)
                transitions.append([state] + [tails[0]] * (p - 1))
            return self.api.Automaton(p, transitions, outputs)

        for p, d, values in [
            (2, 3, {}),
            (2, 6, {1: 1}),
            (2, 3, {1: 1, 4: 1, 13: 1}),
            (3, 2, {1: 1, 3: 2, 7: 1, 15: 2}),
            (2, 3, {1: 1, 2: 1, 13: 1}),
            (3, 6, {1: 2, 7: 1, 42: 1}),
        ]:
            A = finite(p, values)
            for n in range(130):
                check(A.coefficient(n) == values.get(n, 0), p=p, n=n)
                w = word(n, p)
                check(
                    tuple(self.api.digits(n, p)) == w and self.api.number(w, p) == n,
                    n=n,
                    p=p,
                )
            contained, bad = self.api.off_base(A, d)
            outsiders = [n for n in values if not rep(n, d)]
            if outsiders:
                check(
                    bad["index"] in outsiders
                    and bad["component_residue"] == values[bad["index"]]
                    and "pump_indices" not in bad,
                    bad=bad,
                )
            else:
                check(
                    bad is None and contained == sorted(values), p=p, d=d, vals=values
                )
            self.count["finite_padded_graph_fixtures"] += 1
        for p, d in ((2, 3), (2, 6), (3, 2), (3, 6), (5, 8)):
            all_pos = self.api.Automaton(p, [[0] + [1] * (p - 1), [1] * p], [0, 1])
            powers = self.api.Automaton(
                p, [[0, 1] + [2] * (p - 2), [1] + [2] * (p - 1), [2] * p], [0, 1, 0]
            )
            for A in (all_pos, powers):
                _, bad = self.api.off_base(A, d)
                first, second, third = bad["pump_indices"]
                check(
                    0 < first < second < third
                    and third - second == p ** bad["pump_length"] * (second - first),
                    bad=bad,
                )
                check(
                    all(A.coefficient(n) == 1 for n in (first, second, third))
                    and not rep(bad["index"], d),
                    bad=bad,
                )
                if A is powers:
                    check(
                        all(
                            len([i for i in word(n, p) if i == 1]) == 1
                            and set(word(n, p)) <= {0, 1}
                            for n in (first, second, third)
                        ),
                        bad=bad,
                    )
                self.count["infinite_graph_pump_fixtures"] += 1
        excluded = finite(2, {1: 1, 5: 1})
        # Canonical patterns 1, 101, 10101,... read least significant digit first.
        # Outputs on padded words are unused by the canonical product test.
        bands = [[3, 1], [2, 3], [3, 1], [3, 3]]
        pairs = list(product(range(4), range(len(excluded.outputs))))
        ix = {w: i for i, w in enumerate(pairs)}
        A = self.api.Automaton(
            2,
            [
                [ix[(bands[s][r], excluded.transitions[t][r])] for r in range(2)]
                for s, t in pairs
            ],
            [int(s == 1 and not excluded.outputs[t]) for s, t in pairs],
        )
        for extra, want in [
            ([], 1),
            ([1], 5),
            ([5], 1),
            ([1, 5, 5], None),
            ([1, 5, 8], 8),
            ([1, 5, 16], 16),
        ]:
            got, _ = self.api._on_base(A, 2, extra)
            check(got == want, extra=extra, got=got, want=want)
            self.count["finite_union_product_fixtures"] += 1
        for m, d in [(1, 2), (2, 1), (-1, 3), (6, 0)]:
            try:
                self.api.decide((1,), m, d)
            except ValueError:
                pass
            else:
                check(False, m=m, d=d)
        for p, a in [(4, 1), (2, 0), (1, 1)]:
            try:
                self.api.coefficient_automaton((1,), p, a)
            except ValueError:
                pass
            else:
                check(False, p=p, a=a)
        machine = self.api.coefficient_automaton((1, 0, 1), 2, 1)
        invalid = []
        for n in (-1, -37):
            invalid.append((self.api.digits, (n, 2)))
            invalid.append((machine.coefficient, (n,)))
        for base in (-3, 0, 1):
            invalid.extend(
                [
                    (self.api.digits, (0, base)),
                    (self.api.digits, (17, base)),
                    (self.api.number, ((), base)),
                    (self.api.number, ((1,), base)),
                    (self.api.is_repunit, (0, base)),
                    (self.api.is_repunit, (1, base)),
                ]
            )
        for function, args in invalid:
            try:
                function(*args)
            except ValueError:
                continue
            raise AssertionError((function.__name__, args))
        check(machine.coefficient(0) == 0 and machine.coefficient(1) == 1)
        check(not self.api.is_repunit(-1, 2))
        P = (1, 0, 0, -4) + (0,) * 8 + (-6, 0, 0)
        cli = subprocess.run(
            [
                sys.executable,
                "-B",
                self.api.__file__,
                "--modulus",
                "12",
                "--base",
                "3",
                "--coefficients",
                *map(str, P),
            ],
            check=True,
            capture_output=True,
            text=True,
        )
        check(json.loads(cli.stdout) == self.api.decide(P, 12, 3), out=cli.stdout)
        self.count["invalid_argument_checks"] = 7 + len(invalid)
        self.count["signed_cli_cases"] = 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, required=True)
    parser.add_argument(
        "--section",
        nargs="+",
        choices=[
            "automata_grid",
            "decision_grid",
            "samples",
            "adversarial",
            "higher_moduli",
            "equivalent",
            "fixtures",
        ],
    )
    opts = parser.parse_args()
    source = opts.source.resolve()
    spec = importlib.util.spec_from_file_location("reviewed_repunit_decision", source)
    api = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = api
    spec.loader.exec_module(api)
    audit = Run(api)
    sections = opts.section or [
        "fixtures",
        "automata_grid",
        "decision_grid",
        "samples",
        "adversarial",
        "higher_moduli",
        "equivalent",
    ]
    out = {
        "source_sha256": sha256(source.read_bytes()).hexdigest(),
        "python": sys.version.split()[0],
        "stages": {},
    }
    import resource
    from datetime import datetime

    out["started_utc"] = datetime.now(UTC).isoformat()
    all_start = perf_counter()
    for name in sections:
        start = perf_counter()
        print("Checking " + name, file=sys.stderr, flush=True)
        result = getattr(audit, name)()
        out["stages"][name] = {"seconds": round(perf_counter() - start, 3)}
        if result is not None:
            out["stages"][name]["detail"] = result
    out.update(
        counts=dict(sorted(audit.count.items())),
        negative_reasons=dict(audit.by_reason),
        max_states=audit.max_states,
        max_witness_index=audit.max_index,
        max_pumped_index=audit.max_pump_index,
        max_visited_product=audit.maximum_product,
        max_resident_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
        seconds=round(perf_counter() - all_start, 3),
        status="PASS",
    )
    print(json.dumps(out, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
