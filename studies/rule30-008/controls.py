"""Reproduce four specified causal comparisons without using center shifts as sources."""
import json


def read_cones(i, j, b):
    start = (1 << i) + 18
    q, p = 1 << j, 1 << b
    pivot = start + p + 1
    row = 1 << pivot
    whole = late = 0
    for t in range(start + p):
        if t == start + q:
            first = (whole >> pivot) & 1
            taps = [(whole >> (pivot + k * q)) & 1 for k in (-2, 2)]
            center_short = (row >> pivot) & 1
        bond = row & (row >> 1)
        if t >= start:
            whole = (whole << 1) ^ whole ^ (whole >> 1) ^ bond
        if t >= start + q:
            late = (late << 1) ^ late ^ (late >> 1) ^ bond
        row = (row << 1) ^ (row | (row >> 1))
    contrast = first ^ ((whole >> pivot) & 1)
    slab = (late >> pivot) & 1
    assert taps == [0, 0]
    assert contrast == ((row >> pivot) & 1) ^ center_short ^ (i == j)
    if (b-j) % 2 == 0:
        assert contrast == slab
    return dict(i=i,j=j,b=b,early_extreme_taps=taps,contrast=contrast,late_slab=slab)


cases = [read_cones(*case) for case in [(8,8,10),(10,10,12),(8,10,12),(8,8,9)]]
assert cases[0]['late_slab'] == 0 and cases[1]['late_slab'] == 1
print(json.dumps(cases, indent=2))
