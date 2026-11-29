"""Small independent controls for the arbitrary-period strip decision."""
from collections import deque
from strip_observer import analyze, components, mixed_words, path, reachable


def reference_columns():
    west = [845]
    center, east = 845, 2677
    for _ in range(138):
        center, east = ((center >> 1) | ((center & 1) << 11)) ^ (center | east), center
        west.append(center)
    assert (center, east) == (845, 2677)
    return [west[-x % 138] for x in range(138)]


def successors(word, width, node):
    phase, packed = node
    cells = [int(word[phase])] + [(packed >> n) & 1 for n in range(width)]
    dest = set()
    for last in (0, 1):
        bits = cells + [last]
        row = sum((bits[n] ^ (bits[n+1] | bits[n+2])) << n for n in range(width))
        dest.add(((phase+1) % len(word), row))
    return dest


def check_mixed(word, width, initial):
    result = analyze(word, width, initial)
    assert result['verdict'] == 'mixed strip'
    stem = result['approach']
    a, b = result['first'], result['second']
    assert stem[0] == (0, initial) and stem[-1] == a[0] == b[0] == a[-1] == b[-1]
    assert len(a) == len(b)
    for walk in (stem, a, b):
        for u, v in zip(walk, walk[1:]):
            assert v in successors(word, width, u)
    j = result['mismatch_offset']
    assert 0 <= j < len(a)-1 and a[j][0] == b[j][0]
    assert word[a[j][0]] == '0' and ((a[j][1] ^ b[j][1]) & 1)
    print(f'Word {word}, width {width}, prefix {initial}: mixed, two checked loops of length {len(a)-1}, differing at offset {j}.')


def check_reference(x, width, word, expected):
    cols = reference_columns()
    assert all(int(word[t % len(word)]) == (cols[x] >> t) & 1 for t in range(12))
    initial = sum((cols[x+j+1] & 1) << j for j in range(width))
    assert initial == expected
    result = analyze(word, width, initial)
    assert result['verdict'] == 'every strip path has eventually periodic mask'
    assert result['component_periods'] == [12] and result['reachable_states'] == 116
    # Independently check the actual phase-labelled mask against every possible eastern input.
    visited = set()
    pending = [(0, initial)]
    while pending:
        t, row = pending.pop()
        if (t, row) in visited:
            continue
        visited.add((t, row))
        observed = int(word[t % len(word)]) | (row & 1)
        assert observed == (((cols[x] | cols[x+1]) >> t) & 1)
        children = successors(word, width, (t % len(word), row))
        pending.extend(((t+1) % 12, r) for _, r in children)
    assert len(visited) == 116
    print(f'Word {word}, width {width}, prefix {initial}: all {len(visited)} reachable phase-states match the known period-12 mask.')


def count_control(word, width):
    # Independent component test. Labels must be a cyclic word on the component.
    # A root cycle supplies the reference word. Its primitive period determines
    # a unique temporal offset for each reachable vertex if all outputs agree.
    graph = {(t, r): successors(word, width, (t, r))
             for t in range(len(word)) for r in range(2**width)}
    reverse = {u: [] for u in graph}
    for u, neighbors in graph.items():
        for v in neighbors:
            reverse[v].append(u)
    ambiguous = set()
    for part in components(graph):
        root = min(part)
        local = {u: [v for v in graph[u] if v in part] for u in part}
        if not local[root]:
            continue
        first = local[root][0]
        cycle = [root] + path(reachable(first, local.__getitem__), root)[:-1]
        label = lambda u: int(word[u[0]]) | (u[1] & 1)
        pattern = [label(v) for v in cycle]
        q = next(j for j in range(1, len(pattern)+1)
                 if all(pattern[i] == pattern[(i+j) % len(pattern)] for i in range(len(pattern))))
        parent = reachable(root, local.__getitem__)
        depths = {root: 0}
        for v, u in parent.items():
            if u is not None:
                depths[v] = (depths[u]+1) % q
        if any(label(u) != pattern[depths[u]] or
               any(depths[v] != (depths[u]+1) % q for v in local[u]) for u in part):
            ambiguous.update(part)
    pending = deque(ambiguous)
    while pending:
        for u in reverse[pending.popleft()]:
            if u not in ambiguous:
                ambiguous.add(u)
                pending.append(u)
    answer = {r for t, r in ambiguous if t == 0}
    assert answer == mixed_words(word, width)
    return answer


if __name__ == '__main__':
    check_reference(0, 29, '101100', 245969145)
    check_reference(22, 7, '111101110111', 58)
    check_mixed('10', 1, 0)
    check_mixed('101100', 3, 0)
    check_mixed('111101110111', 7, 0)
    w = '111101110111'
    bad7, bad8 = (count_control(w, width) for width in (7, 8))
    assert (len(bad7), len(bad8)) == (85, 158)
    assert {r % 128 for r in bad8} <= bad7
    children = [sum(((r in bad8)+((r+128) in bad8)) == n for r in bad7) for n in range(3)]
    assert children == [2, 8, 75] and 0 in bad7 and 0 not in bad8 and 128 in bad8
    print('Two component tests agree: width 7 has 85 mixed and 43 forcing prefixes; width 8 has 158 mixed and 98 forcing. Mixed parents with 0, 1, 2 mixed children:', children)
