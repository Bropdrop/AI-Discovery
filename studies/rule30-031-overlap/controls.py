"""Check the concrete six-phase chamber from four-cell Rule 30 updates."""
from itertools import product


def step(left, center, right):
    return left ^ (center | right)


def block(right, center, next_center, second_right):
    if right:
        return next_center ^ second_right
    return (center ^ second_right) if next_center else center


def transitions(phase, source):
    center_word = (1, 0, 1, 1, 0, 0)
    c, d, e, f = (center_word[(phase + i) % 6] for i in range(4))
    required = tuple(source[(phase + i) % 12] for i in range(3))
    edges = set()
    for r, s, u, v in product((0, 1), repeat=4):
        rr, ss, uu = step(c, r, s), step(r, s, u), step(s, u, v)
        rrr, sss = step(d, rr, ss), step(rr, ss, uu)
        readings = block(r, c, d, s), block(rr, d, e, ss), block(rrr, e, f, sss)
        if readings == required:
            edges.add(((phase, r, rr), ((phase + 1) % 12, rr, rrr)))
    return edges


def recurrent_edges(edges):
    # A finite path can occupy only the recurrent part indefinitely.
    while edges:
        starts = {a for a, _ in edges}
        ends = {b for _, b in edges}
        reduced = {(a, b) for a, b in edges if a in ends and b in starts}
        if reduced == edges:
            break
        edges = reduced
    return edges


def main():
    found = []
    for half in product((0, 1), repeat=6):
        source = half + tuple(1 ^ b for b in half)
        graph = set().union(*(transitions(i, source) for i in range(12)))
        core = recurrent_edges(graph)
        if not core:
            continue
        assert len(core) == 12
        assert len({node[0] for node, _ in core}) == 12
        right_word = ''.join(str(a[1]) for a, _ in sorted(core))
        found.append((''.join(map(str, source)), right_word))
    assert len(found) == 2 and found[0][0][6:] + found[0][0][:6] == found[1][0]
    for source, right in found:
        print(f'source={source} right={right} recurrent_phases=12')
    print('Checked all 64 source clocks forced by the six-tick complement condition.')


if __name__ == '__main__':
    main()
