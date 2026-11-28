"""Independent finite checks for the strip projection. No test extrapolates a bound."""
from itertools import product
import json


def rule(left, center, right):
    return left ^ (center | right)


def evolve(row):
    cone = {i + d for i in row for d in (-1, 0, 1)}
    return {i for i in cone if rule(i - 1 in row, i in row, i + 1 in row)}


def west_step(negative, center):
    row = negative | ({0} if center else set())
    return {i for i in evolve(row) if i < 0}


def projection(word):
    # B is a black tick with a hidden right bit. 0/1 are white ticks with exposed bits.
    return all(word[i:i + 2] != '10' and word[i:i + 3] != '1B1' for i in range(len(word)))


def direct(word):
    states = {False, True}
    for here in word:
        if here != 'B':
            states &= {here == '1'}
        if not states:
            return False
        states = {rule(here == 'B', r, q) for r in states for q in (False, True)}
    return True


def fixed_west(word, row):
    neg = {i for i in row if i < 0}
    assert word[0] == (0 in row)
    prev = ''
    for t, (bit, nxt) in enumerate(zip(word, word[1:])):
        left = -1 in neg
        if bit and nxt == left:
            return t, 'black'
        prev += 'B' if bit else str(int(nxt ^ left))
        if prev.endswith('10'):
            return t, 'within white run'
        if prev.endswith('1B1'):
            return t, 'across isolated black'
        neg = west_step(neg, bit)
    return None


def check():
    counts = []
    for n in range(6):
        words = [''.join(v) for v in product('B01', repeat=n)]
        assert all(direct(w) == projection(w) for w in words)
        counts.append(sum(map(direct, words)))
    first = {}
    for right in product((0, 1), repeat=4):
        row = {0} | {j for j, bit in enumerate(right, 1) if bit}
        out = []
        for _ in range(5):
            out.append(str(int(0 in row)))
            row = evolve(row)
        first.setdefault(''.join(out), []).append(''.join(map(str, right)))
    assert sorted(first) == ['11001', '11011']
    tests = []
    row = {0}
    # One candidate per (T,P): use the genuine first P readings so no
    # candidate is discarded merely because a different word was selected.
    for age in (0, 1, 2, 3):
        probe = row
        reads = []
        for _ in range(7):
            reads.append(int(0 in probe))
            probe = evolve(probe)
        for p in (2, 3, 5, 7):
            word = reads[:p]
            candidate = (word * 49)[:49]
            failure = fixed_west(candidate, row)
            tests.append(dict(age=age, period=p, word=''.join(map(str, word)),
                              first_failed_transition=failure))
        row = evolve(row)
    age_two = evolve(evolve({0}))
    crossing = fixed_west([0, 0, 1, 0, 0], age_two)
    assert crossing == (3, 'across isolated black')
    assert fixed_west([1, 1, 0, 0, 0], {0}) == (3, 'within white run')
    return dict(cross_period_control=dict(age=2, candidate='001001...', failure=crossing),
                finite_projection_lengths=list(range(6)), passing_words=counts,
                five_tick_cone=first, singleton_controls=tests,
                controls_horizon_transitions=48)


if __name__ == '__main__':
    print(json.dumps(check(), indent=2))
