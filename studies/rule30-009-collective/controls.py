"""Direct independent controls for the collective residual identities."""
import json
from itertools import combinations


def terminal(m):
    return 4 * m + 2


def time(n, m):
    return 2 * n + 2 + 2 * m


def lengths(i, exponents):
    return [4 + 2 ** (i - 2) + 2 ** (j - 2) for j in exponents]


def step(row):
    return row ^ ((row << 1) | (row << 2))


def bit(row, h):
    return (row >> h) & 1


def triangle_probes(ray_lengths):
    # The independent left-edge packed implementation reads exactly the four
    # bridge sites required for each selected triangle; it never needs all gates.
    triples = list(combinations(ray_lengths, 3))
    coordinates = {(v, k) for m, n, p in triples for v, k in ((n, m), (n, n), (p, m), (p, n))}
    taps = {}
    for v, k in coordinates:
        taps.setdefault(time(v, k), []).append((v, k))
    row, values = 1, {}
    for t in range(max(taps) + 1):
        for v, k in taps.get(t, ()):
            values[v, k] = bit(row, 2 + 4 * k)
        row = (row << 2) ^ ((row << 1) | row)
    return [{"lengths": [m, n, p], "defect": values[n, m] ^ values[n, n] ^ values[p, m] ^ values[p, n]}
            for m, n, p in triples]


def scale_probe(m, n, p):
    q = 2 * (n - m)
    ratio, rem = divmod(p - n, n - m)
    assert rem == 0 and ratio >= 1
    H, K = terminal(n), terminal(p)
    first, new = time(n, m), time(p, n)
    assert first == H - q and new == K - ratio * q
    early, late = 1, 1
    for _ in range(q):
        late = step(late)
    block_ticks = {new + j * q for j in range(ratio - 1)}
    blocks = drift = 0
    snapshots = {}
    for t in range(K + 1):
        error = early ^ late
        if t in (first, new, K):
            snapshots[t] = (early, error)
        if t in block_ticks:
            blocks ^= bit(error, K)
        if first <= t < first + K - H:
            h = H + t - first
            drift ^= bit(error, h + 1) ^ (bit(early, h - 1) & bit(error, h)) ^ (
                (1 ^ bit(late, h)) & bit(error, h - 1))
        early, late = step(early), step(late)
    short = bit(snapshots[first][1], H)
    long = bit(snapshots[new][0] ^ snapshots[K][0], K)
    assert long == short ^ blocks ^ drift
    return dict(lengths=[m, n, p], base_lag=q, ratio=ratio, old_residual=short,
                earlier_blocks=blocks, observation_drift=drift, new_residual=long)


if __name__ == "__main__":
    groups = [lengths(8, [8, 10, 12, 14]), lengths(10, [10, 12, 14]),
              lengths(8, [9, 11, 13]), [0, 1, 2], [0, 516, 1284]]
    print(json.dumps({"scale_transfer": scale_probe(*groups[0][:3]),
                      "triangle_probes": [r for group in groups for r in triangle_probes(group)]}, indent=2))
