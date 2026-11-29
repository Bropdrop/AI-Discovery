"""Mixed-block grammar, finite depth projections and a failed composition control."""
from strip_controls import Strip
import json

A = '00000011'
B = '00000000001'
D = '01111111'


def east_paths(word, start):
    paths = {(start, '')}
    for bit in word:
        c = int(bit)
        paths = {
            ((((u << 1) | c) ^ (u | (u >> 1) | (r << 5))) & 63, obs + str(c | (u & 1)))
            for u, obs in paths for r in (0, 1)
        }
    return paths


def check_grammar():
    regions = [0x1010101010101010, 0xa082a08220808082]
    states = [{i for i in range(64) if (mask >> i) & 1} for mask in regions]
    anchor = {e for start in range(64) for mid, _ in east_paths(A, start)
              for e, _ in east_paths(B, mid)}
    assert anchor <= states[0]
    for new, word in enumerate([B, A]):
        for old, domain in enumerate(states):
            response = str(old) * 2 + '1' * (len(word) - 2)
            for source in domain:
                assert all(out == response and target in states[new]
                           for target, out in east_paths(word, source))
    return {'anchor_terminal_east_codes': sorted(anchor), 'boundary_regions': [sorted(s) for s in states],
            'description': 'Bit 0 here encodes site +1; A sets the next mode to 1 and B to 0.'}


def compare_widths():
    coarse = None
    chain = {}
    for east in [6, 7, 8, 9]:
        g = Strip('10', 1, east)
        comp, = g.components()
        assert any(len(cs) > 1 for cs in g.cyclic_classes(comp))
        if coarse is not None:
            small_graph, small_comp = coarse
            def project(v):
                phase, row = divmod(v, g.mod)
                return phase * small_graph.mod + (row % small_graph.mod)
            image = set(map(project, comp))
            assert image <= small_comp
            for x in comp:
                assert all(project(y) in small_graph.graph[project(x)] for y in g.graph[x])
        else:
            image = None
        chain[east] = {'cyclic_component_size': len(comp), 'image_size_in_previous_width': len(image) if image else None}
        coarse = g, set(comp)
    assert [chain[k]['cyclic_component_size'] for k in chain] == [75, 132, 228, 398]
    pair = g.competing(comp)
    chain_witness = {}
    for east in chain:
        small = Strip('10', 1, east)
        def project(v):
            phase, row = divmod(v, g.mod)
            return phase * small.mod + (row % small.mod)
        records = [small.record([project(v) for v in path]) for path in pair]
        assert records[0]['rows'][0] == records[1]['rows'][0] and records[0]['mask'] != records[1]['mask']
        assert records[0]['mask'] == g.record(pair[0])['mask']
        # At a narrower width the old rightmost observed cell becomes the
        # next step's external input. record() supplies an equivalent input.
        chain_witness[east] = records
    return chain, chain_witness


def check_failed_composition():
    g = Strip(A + D)
    comp, = g.components()
    assert len(comp) == 418
    loops = [g.record(p) for p in g.competing(comp)]
    assert loops[0]['mask'] != loops[1]['mask']
    return {'clock': A + D, 'size': len(comp), 'loops': loops}


if __name__ == '__main__':
    chain, witnesses = compare_widths()
    print(json.dumps({'grammar': check_grammar(), 'alternating': chain,
                      'compatible_finite_witnesses': witnesses,
                      'failed_composition': check_failed_composition()}, indent=2))
