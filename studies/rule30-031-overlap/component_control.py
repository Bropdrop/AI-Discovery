"""Recurrent phase-zero candidates for the seven- and eight-cell strip controls.

Bit 0 is the cell immediately east of the driver. All exterior inputs are
admissible. Counts describe the relaxed graphs, not singleton occurrences.
Run with python -B component_control.py from any working directory.
"""

from math import gcd

from observer_controls import successors
from strip_observer import components, inspect_component, mixed_words, reachable, strip_rule


WORD = '111101110111'


def mixed_by_cyclic_classes(graph, part, mask):
    """Independent check using the cyclic classes of a strongly connected graph."""
    root = min(part)
    local = {u: [v for v in graph[u] if v in part] for u in part}
    if not local[root]:
        return False
    parents = reachable(root, local.__getitem__)
    depth = {root: 0}
    for vertex, parent in parents.items():
        if parent is not None:
            depth[vertex] = depth[parent] + 1

    # All paths advance one class per step modulo the gcd of cycle lengths.
    period = 0
    for u, children in local.items():
        for v in children:
            period = gcd(period, depth[u] + 1 - depth[v])
    assert period > 0
    labels = {}
    for v in part:
        residue = depth[v] % period
        if labels.setdefault(residue, mask(v)) != mask(v):
            return True
    return False


def measure(width):
    packed_step, mask = strip_rule(WORD, width)
    graph = {(phase, row): successors(WORD, width, (phase, row))
             for phase in range(len(WORD)) for row in range(1 << width)}
    assert all(set(packed_step(u)) == children for u, children in graph.items())

    all_cyclic = set()
    mixed = []
    for part in components(graph):
        period, loops = inspect_component(graph, part, mask)
        assert bool(loops) == mixed_by_cyclic_classes(graph, part, mask)
        if period or loops:
            all_cyclic.update(part)
        if loops:
            mixed.append(part)

    # Exactly one mixed component is found at either of the two tested widths.
    assert len(mixed) == 1
    component, = mixed
    rows = {row for phase, row in component if phase == 0}
    possible = mixed_words(WORD, width)
    cyclic_phase_zero = {row for phase, row in all_cyclic if phase == 0}
    assert possible & cyclic_phase_zero == rows
    phase_counts = [sum(t == phase for t, _ in component) for phase in range(len(WORD))]
    # Index b records the number with strictly more than b occupied sites.
    by_budget = [sum(row.bit_count() > b for row in rows) for b in range(width+1)]

    expected = {
        7: (85, [31, 34, 33, 28, 26, 23, 20, 26, 30, 29, 30, 30],
            [30, 27, 23, 16, 6, 4, 1, 0]),
        8: (158, [46, 50, 49, 44, 37, 34, 31, 36, 44, 45, 45, 45],
            [46, 43, 37, 29, 15, 6, 3, 0, 0]),
    }
    assert (len(possible), phase_counts, by_budget) == expected[width]
    print(f'Width {width}: {len(possible)} phase-zero starts can reach a mixed component; '
          f'{len(rows)} are in its unique mixed component; {len(possible-rows)} are transient.')
    print(f'  mixed component sizes by phase: {phase_counts}')
    print(f'  phase-zero counts with more than b black cells (b=0..{width}): {by_budget}')
    return rows


if __name__ == '__main__':
    seven, eight = measure(7), measure(8)
    projections = {row % 128 for row in eight}
    assert projections <= seven
    assert sorted(seven - projections) == [30, 50, 64, 114]
    print(f'Width 8 projects to {len(projections)} of the {len(seven)} width-seven phase-zero '
          f'rows; no width-eight mixed-component lift for {sorted(seven-projections)}.')
