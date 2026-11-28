"""Coefficient pullback to the first four-site west strip for the original probe."""
q, h, tick = 384, 4370, 2450
rows = [1]
for _ in range(q + tick):
    s = rows[-1]
    rows.append(s ^ ((s << 1) | (s << 2)))
active = {h}
for t in range(tick - 1, -1, -1):
    mask = set()
    for a in active:
        if a <= 7:
            continue
        paths = [a]
        if not ((rows[t] >> (a-2)) & 1):
            paths.append(a-1)
        if not ((rows[t+q] >> (a-1)) & 1):
            paths.append(a-2)
        mask.symmetric_difference_update(paths)
    west = 2*(q+t)
    active = {a for a in mask if 0 <= a <= west}
    offsets = {west-a for a in active}
    if offsets <= {0,1,2,3}:
        assert (t, offsets) == (1116, {1,3})
        print('At tick 1116 the projected mask has west offsets 1 and 3.')
        break
else:
    raise AssertionError('four-site strip never reached')
