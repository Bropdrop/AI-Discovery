"""Two finite, direct checks of the observation masks in Eliminate.lean."""

def comparison(i, j):
    a, b = 2**i+1, 2**j+1
    rows = [{0}]
    while len(rows) <= 2*b:
        t = len(rows)
        old = rows[-1]
        rows.append({x for x in range(-t,t+1)
                     if (x-1 in old) ^ ((x in old) or (x+1 in old))})
    masks = {x:{x} for x in range(-b,b+1)}
    obs = []
    for t in range(b+1):
        obs.append(masks[0])
        if t < b:
            masks = {x:masks[x-1] ^
                     (set() if x+1 in rows[a+t] else masks[x]) ^
                     (set() if x in rows[b+t] else masks[x+1])
                     for x in range(-b+t+1,b-t)}
    v = obs[-1].copy()
    used = [b]
    for k in reversed(range(b)):
        if -k in v:
            v ^= obs[k]
            used.append(k)
    active = v & (rows[a]^rows[b])
    exact = sum((0 in rows[a+k])^(0 in rows[b+k]) for k in used) % 2
    assert len(active) % 2 == exact
    return sorted(used), sorted(v), sorted(active), exact

if __name__ == '__main__':
    expected = {
        (1, 3): ([0, 2, 3, 8, 9], [-9, 1, 4, 7], [-9, 1, 7], 1),
        (2, 4): ([1, 2, 3, 7, 8, 10, 15, 16, 17],
                 [-17, 1, 2, 6, 8, 9], [-17, 1, 2, 6], 0),
    }
    for pair, record in expected.items():
        result = comparison(*pair)
        assert result == record
        print(pair, result)
