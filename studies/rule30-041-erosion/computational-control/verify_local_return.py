"""Targeted richer-collar check for the already identified ancestry loop.

No search is performed. The two complete singleton rows are recomputed in
opposite bit orientation to the ancestry search, including their next rows.
"""
import json
from pathlib import Path

endpoints = {29829: -18, 29843: -4}
needed = {a+d for a in endpoints for d in (0, 1)}
rows = {}
packed = 1
for age in range(max(needed)+1):
    if age in needed:
        rows[age] = packed
    packed = (packed << 2) ^ ((packed << 1) | packed)


def bit(age, pos):
    return (rows[age] >> (age+pos)) & 1


def exact_width(age, endpoint):
    n = 0
    while bit(age, endpoint-n) == (1 ^ (n % 2)):
        n += 1
    return n


def observe(age, dx):
    return bit(age, endpoints[age]+dx)


first_west = next(d for d in range(1, 9) if observe(29829, -d) != observe(29843, -d))
first_east = next(d for d in range(1, 9) if observe(29829, d) != observe(29843, d))
common = ''.join(map(str, (observe(29829, d) for d in range(-4, 4))))
assert (first_west, first_east, common) == (5, 4, '00101100')
assert all(observe(29829, d) == observe(29843, d) for d in range(-4, 4))
assert all(exact_width(a, r) == 4 for a, r in endpoints.items())
assert all(a-r+exact_width(a, r)-1 == 29850 for a, r in endpoints.items())
next_observations = [
    {'age': a, 'endpoint': r,
     'old_eastern_five': ''.join(str(observe(a, d)) for d in range(1, 6)),
     'next_bit_at_old_endpoint_plus_three': bit(a+1, r+3),
     'next_width_at_endpoint_plus_two': exact_width(a+1, r+2),
     'next_width_at_endpoint_plus_four': exact_width(a+1, r+4)}
    for a, r in endpoints.items()
]
assert next_observations[0]['old_eastern_five'] == '10001'
assert next_observations[1]['old_eastern_five'] == '10011'
assert [v['next_bit_at_old_endpoint_plus_three'] for v in next_observations] == [0, 1]
assert [v['next_width_at_endpoint_plus_two'] for v in next_observations] == [5, 5]
assert [v['next_width_at_endpoint_plus_four'] for v in next_observations] == [7, 1]
report = {
    'verified_ages': [29829, 29843], 'endpoints': [-18, -4], 'width': 4,
    'common_ray_index': 29850,
    'common_inclusive_offsets': [-4, 3], 'common_word_west_to_east': common,
    'symmetric_common_radius': 3,
    'first_difference_west': -first_west, 'first_difference_east': first_east,
    'next_observations': next_observations,
    'potential_scope': 'Rules out a potential of width, ray index and radius<=3 row-neighborhood that is nondecreasing on each actual ancestry edge and strictly increasing on every four-gain.',
    'limitation': 'Does not rule out radius4 or greater, additional history, or potentials that allow losses. Forward ancestry is multivalued; no unique endpoint update is assumed.',
}
Path('local_state_return_verified.json').write_text(json.dumps(report, indent=2)+'\n')
print(json.dumps(report, indent=2))
