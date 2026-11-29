"""Check whether all paths of a finite periodic-center strip have a periodic mask.

Bit zero of the initial strip is site +1. The unknown next eastern cell may
take either value at each step. A mixed result describes this relaxation.
"""

import argparse
from collections import deque
import json


def reachable(initial, successors, stop=None):
    """The parent map also recovers one finite witness path to each node."""
    parents = {initial: None}
    queue = deque([initial])
    while queue:
        node = queue.popleft()
        if stop is not None and stop(node):
            break
        for dest in successors(node):
            if dest not in parents:
                parents[dest] = node
                queue.append(dest)
    return parents


def path(parents, end):
    nodes = []
    while end is not None:
        nodes.append(end)
        end = parents[end]
    return nodes[::-1]


def components(graph):
    """Kosaraju's algorithm on the reachable part of the strip."""
    seen = set()
    finished = []
    for start in graph:
        if start in seen:
            continue
        stack = [(start, False)]
        while stack:
            node, done = stack.pop()
            if done:
                finished.append(node)
            elif node not in seen:
                seen.add(node)
                stack.append((node, True))
                stack.extend((v, False) for v in graph[node] if v not in seen)
    reverse = {v: [] for v in graph}
    for u, neighbors in graph.items():
        for v in neighbors:
            reverse[v].append(u)
    remaining = set(graph)
    for start in reversed(finished):
        if start not in remaining:
            continue
        part = reachable(start, lambda v: (w for w in reverse[v] if w in remaining))
        remaining.difference_update(part)
        yield set(part)


def strip_rule(word, width):
    if not word or set(word) - {'0', '1'} or width < 1:
        raise ValueError('Supply a binary period word, a positive strip width and fitting initial bits.')
    period = len(word)
    clip = 2**width - 1

    def step(state):
        phase, row = state
        west = (row << 1) | int(word[phase])
        return tuple(sorted({((phase + 1) % period,
                              (west ^ (row | (row >> 1) | (east << (width-1)))) & clip)
                             for east in (0, 1)}))

    def mask(state):
        phase, row = state
        return int(word[phase]) | (row & 1)

    return step, mask


def inspect_component(graph, component, mask):
    """Return a period for a uniform component or two incompatible loops."""
    root = min(component)
    inside = {u: [v for v in graph[u] if v in component] for u in component}
    if not inside[root]:
        return 0, None

    def together(pair):
        u, v = pair
        return ((a, b) for a in inside[u] for b in inside[v])

    def disagrees(pair):
        return mask(pair[0]) != mask(pair[1])

    pairs = reachable((root, root), together, stop=disagrees)
    mismatch = next((pair for pair in pairs if disagrees(pair)), None)
    if mismatch is None:
        neighbor = inside[root][0]
        back = path(reachable(neighbor, inside.__getitem__), root)
        return len(back), None

    # Equal-length outward paths, completed to equal-length loops by
    # traversing the other outward-and-return path after each own return.
    outward = path(pairs, mismatch)
    left, right = map(list, zip(*outward))
    back_left = path(reachable(left[-1], inside.__getitem__), root)
    back_right = path(reachable(right[-1], inside.__getitem__), root)
    a = left + back_left[1:]
    b = right + back_right[1:]
    loop1, loop2 = a + b[1:], b + a[1:]
    j = len(outward) - 1
    assert loop1[0] == loop2[0] == loop1[-1] == loop2[-1] == root
    assert j < len(loop1) - 1 == len(loop2) - 1 and mask(loop1[j]) != mask(loop2[j])
    assert all(v in graph[u] for walk in (loop1, loop2) for u, v in zip(walk, walk[1:]))
    return 0, dict(first=loop1, second=loop2, mismatch_offset=j)


def analyze(word, width, initial=0):
    step, mask = strip_rule(word, width)
    if not 0 <= initial < 2**width:
        raise ValueError('Initial bits exceed the strip width.')
    start = (0, initial)
    stems = reachable(start, step)
    graph = {v: step(v) for v in stems}
    periods = []
    for component in components(graph):
        period, mixed = inspect_component(graph, component, mask)
        if mixed:
            return dict(verdict='mixed strip', approach=path(stems, mixed['first'][0]), **mixed)
        if period:
            periods.append(period)
    return dict(verdict='every strip path has eventually periodic mask',
                reachable_states=len(graph), component_periods=periods)


def mixed_words(word, width):
    """All initial phase-zero rows from which an incompatible component is reachable."""
    step, mask = strip_rule(word, width)
    graph = {(t, r): step((t, r)) for t in range(len(word)) for r in range(2**width)}
    reverse = {u: [] for u in graph}
    for u, neighbors in graph.items():
        for v in neighbors:
            reverse[v].append(u)
    mixed_nodes = set()
    for component in components(graph):
        _, mixed = inspect_component(graph, component, mask)
        if mixed:
            mixed_nodes.update(component)
    queue = deque(mixed_nodes)
    while queue:
        for u in reverse[queue.popleft()]:
            if u not in mixed_nodes:
                mixed_nodes.add(u)
                queue.append(u)
    return {r for t, r in mixed_nodes if t == 0}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('word')
    parser.add_argument('width', type=int)
    parser.add_argument('--initial', type=int, default=0,
                        help='packed initial right prefix, least significant bit is site +1')
    parser.add_argument('--count', action='store_true', help='classify every initial row at phase zero')
    args = parser.parse_args()
    if args.count:
        count = len(mixed_words(args.word, args.width))
        print(json.dumps(dict(mixed=count, forcing=2**args.width-count)))
    else:
        print(json.dumps(analyze(args.word, args.width, args.initial)))
