"""Verify an actual singleton gain/loss loop independently of search_paths.py.

The singleton is generated in the opposite packed orientation. The subsequent
neighborhood evolves by scalar lookup in Rule 30's eight-entry truth table.
"""
import json
from pathlib import Path

path = json.loads(Path('compensated_actual_path.json').read_text())
base = path['launch_age']
packed = 1
for _ in range(base):
    packed = (packed << 2) ^ ((packed << 1) | packed)
row = {x: (packed >> (base+x)) & 1 for x in range(-40, 17)}
verified = []
for index, (age, endpoint, n, outgoing) in enumerate(path['route']):
    assert age == base + len(verified)
    assert all(row[endpoint-i] == (1 ^ (i % 2)) for i in range(n))
    assert row[endpoint-n] != (1 ^ (n % 2))
    if index + 1 < len(path['route']):
        next_age, next_endpoint, next_width, _ = path['route'][index + 1]
        assert next_age == age + 1
        assert next_width >= 4
        shift, gain = {'hold': (0, -1), 'two': (2, 1), 'four': (4, 3)}[outgoing]
        assert next_endpoint == endpoint + shift
        assert next_width == n + gain
        # Check the actual predecessor branch, independently of the labels
        # and endpoint sequence emitted by the search program.
        if outgoing == 'hold':
            assert row[next_endpoint] == 1
        elif outgoing == 'two':
            assert [row[endpoint + i] for i in range(1, 4)] == [1, 0, 0]
        else:
            assert [row[endpoint + i] for i in range(1, 6)] == [1, 0, 0, 0, 1]
    verified.append({'age': age, 'endpoint': endpoint, 'exact_width': n,
                     'eastern_pair': [row[endpoint+1], row[endpoint+2]],
                     'outgoing_move': outgoing})
    row = {x: (30 >> (4*row[x-1]+2*row[x]+row[x+1])) & 1
           for x in range(min(row)+1, max(row))}
loop = [r for r in verified if 29829 <= r['age'] <= 29843]
assert loop[0]['exact_width'] == loop[-1]['exact_width'] == 4
assert loop[0]['eastern_pair'] == loop[-1]['eastern_pair'] == [1, 0]
moves = [r['outgoing_move'] for r in loop[:-1]]
counts = {k: moves.count(k) for k in ['hold', 'two', 'four']}
assert counts == {'hold': 9, 'two': 3, 'four': 2}
assert 3*counts['four']+counts['two']-counts['hold'] == 0
report = {'verification': 'independent opposite packed orientation, scalar Rule30 lookup, and predecessor-branch checks',
          'start': loop[0], 'finish': loop[-1], 'moves': counts,
          'net_width_gain': 0,
          'scope': 'Finite actual-singleton counterexample to a width/eastern-pair potential nondecreasing at every ancestry step and strictly increasing at every four-gain; no unbounded conclusion.',
          'all_observations': verified}
Path('compensation_verified.json').write_text(json.dumps(report, indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items() if k != 'all_observations'}, indent=2))
