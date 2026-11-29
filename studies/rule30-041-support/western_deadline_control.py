#!/usr/bin/env python3
"""Reproduce a singleton counterexample to a uniform western-test deadline.

This is finite computation, not a Lean theorem about the observed launch.
The conditional unbounded-depth reasoning is separately proved in WesternBirth.lean.
"""
import json

S = 124526
forward, reverse = 1, 1
for _ in range(S):
    forward = forward ^ ((forward << 1) | (forward << 2))
    reverse = (reverse << 2) ^ ((reverse << 1) | reverse)
assert (forward >> S) & 1 == (reverse >> S) & 1 == 1
width = 65
west = (forward >> (S + 1)) & ((1 << width) - 1)
v = [(reverse >> (S - d)) & 1 for d in range(1, width + 1)]
assert [(west >> i) & 1 for i in range(width)] == v
start = v.copy()
trace = []
for t in range(width):
    trace.append(v[0])
    assert v[0] == west & 1
    if t % 2 == 0 and v[0] == 0:
        break
    west = (west >> 1) ^ (west | (west << 1))
    v = [(30 >> ((v[i + 1] << 2) | (v[i] << 1) |
                 (v[i - 1] if i else 0))) & 1 for i in range(len(v) - 1)]
assert len(trace) - 1 == 32
assert all(trace[t] for t in range(0, 31, 2))
assert ''.join(map(str, start[:31])) == '1100011110111111011110111100011'
print(json.dumps({
    'launch_age': S,
    'center_black': True,
    'independent_row_orientations_agree': True,
    'scalar_and_packed_western_updates_agree': True,
    'western_prefix_nearest_first': ''.join(map(str, start)),
    'nearest_west_trace': ''.join(map(str, trace)),
    'first_even_white_tick': len(trace) - 1,
    'scope': 'Refutes uniform even western-test failure deadline 30; '
             'does not refute eventual failure or every possible birth-cell bound.',
    'formal_status': 'finite_computation_only',
}, indent=2))
