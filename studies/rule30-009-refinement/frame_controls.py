"""Reproduce the three preselected cuts in right-edge coordinates."""
import json


def step(row):
    # Bit h is the cell at x=t-h. The bit-zero frontier is always black.
    return row ^ ((row << 1) | (row << 2))


def read(row, h):
    return (row >> h) & 1


def probe(i, j, b):
    m, n = ((16 + (1 << i) + (1 << p)) // 4 for p in (j, b))
    q = 2 * (n - m)
    u = (q & -q).bit_length() - 1
    short_depth = 4 * m + 2
    long_depth = 4 * n + 2
    observe = 2 * n + 2 + 2 * m
    early = 1
    late = 1
    for _ in range(q):
        late = step(late)
    error = early ^ late
    assert error.bit_length() == 2 * q + 1
    assert error % (1 << (u + 1)) == 0
    for t in range(observe + 1):
        if t == short_depth:
            short_endpoint = read(early, short_depth)
        if t == observe:
            break
        error ^= ((error << 1) & ~(early << 2)) ^ ((error << 2) & ~(late << 1))
        early, late = step(early), step(late)
        assert error == early ^ late
    bridge = read(early, long_depth)
    end = read(late, long_depth)
    residual = read(error, long_depth)
    assert end ^ bridge == residual
    return {"exponents": [i, j, b], "lengths": [m, n], "lag": q,
            "short_endpoint": short_endpoint, "bridge": bridge, "long_endpoint": end,
            "overlap": short_endpoint ^ bridge, "residual": residual,
            "total": short_endpoint ^ end}


if __name__ == "__main__":
    probes = [probe(8, 8, 10), probe(10, 10, 12), probe(8, 10, 12)]
    assert [(p["overlap"], p["residual"]) for p in probes] == [(0, 1), (1, 1), (0, 0)]
    print(json.dumps(probes, indent=2))
