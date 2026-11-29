"""Compact multiplication of exact clock signatures and a recurrent-branch test.

A missing endpoint pair is unreachable, None denotes multiple output words,
otherwise the integer is the equality class of its unique output word. Colors
are local to one table. No emitted word or full two-execution matrix is stored
when multiplying tables. Run this file to replay the six six-eastern-cell tests.
"""
from collections import deque
from pathlib import Path
import json


def identity(size):
    return [{s: 0} for s in range(size)]


def symbol(bit, east=6):
    width = east + 2  # positions -1, 0, ..., east
    limit = (1 << width) - 1
    table = [{} for _ in range(limit + 1)]
    for s, targets in enumerate(table):
        if ((s >> 1) & 1) != bit:
            continue
        color = int(bool(s & 6))
        for left in (0, 1):
            for right in (0, 1):
                nxt = (((s << 1) | left) ^ (s | s >> 1 | right << (width - 1))) & limit
                targets[nxt] = color
    return table


def product(left, right):
    colors = {}
    result = []
    for row in left:
        endings = {}
        for middle, first in row.items():
            for end, second in right[middle].items():
                if first is None or second is None:
                    entry = None
                else:
                    pair = (first, second)
                    entry = colors.setdefault(pair, len(colors))
                if end in endings and endings[end] != entry:
                    entry = None
                endings[end] = entry
        result.append(endings)
    return result


def clock(word, east=6):
    if not word or set(word) - {'0', '1'}:
        raise ValueError('A nonempty binary clock is required.')
    generators = [symbol(b, east) for b in (0, 1)]
    out = identity(len(generators[0]))
    for letter in word:
        out = product(out, generators[int(letter)])
    return out


def components(edges):
    """Kosaraju SCCs on the supplied directed graph."""
    rev = {s: [] for s in edges}
    for s, targets in edges.items():
        for t in targets:
            rev[t].append(s)
    done = set()
    order = []
    for s in edges:
        if s in done:
            continue
        done.add(s)
        stack = [(s, iter(edges[s]))]
        while stack:
            at, choices = stack[-1]
            nxt = next(choices, None)
            if nxt is None:
                order.append(at)
                stack.pop()
            elif nxt not in done:
                done.add(nxt)
                stack.append((nxt, iter(edges[nxt])))
    while order:
        s = order.pop()
        if s not in done:
            continue
        done.remove(s)
        group = {s}
        queue = deque([s])
        while queue:
            for predecessor in rev[queue.popleft()]:
                if predecessor in done:
                    done.remove(predecessor)
                    group.add(predecessor)
                    queue.append(predecessor)
        yield group


def locking(table):
    # Both walks that leave s and eventually return to s stay in s's SCC.
    base = {s: tuple(row) for s, row in enumerate(table)}
    for group in components(base):
        if len(group) == 1 and (s := next(iter(group))) not in table[s]:
            continue
        inside = {s: [(t, color) for t, color in table[s].items() if t in group] for s in group}
        # These are ordered pairs. The fixed common base of a return must
        # belong to the very same component as the disagreement edge.
        edges = {}
        for s in group:
            for u in group:
                edges[s, u] = {(t, v): a is None or b is None or a != b
                               for t, a in inside[s] for v, b in inside[u]}
        for pair_scc in components(edges):
            if any(s == u for s, u in pair_scc):
                if any(diff and target in pair_scc for pair in pair_scc
                       for target, diff in edges[pair].items()):
                    return False
    return True


def verify():
    expected = json.loads(Path(__file__).with_name('strip_controls.json').read_text())
    for word, groups in expected.items():
        lock = locking(clock(word))
        assert lock == all(scc['locked'] for scc in groups)
        print(word, 'locking' if lock else 'branching')
    a, d = '00000011', '01111111'
    assert not locking(product(clock(a), clock(d)))
    print('The product of the two locking signatures has a competing return.')


if __name__ == '__main__':
    verify()
