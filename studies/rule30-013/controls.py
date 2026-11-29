"""Check the two fixed finite certificates and the additive controls."""

from pathlib import Path
import runpy


def observations(i, j, horizon):
    young, old = 2**i + 1, 2**j + 1
    rows = [1]
    for _ in range(old + horizon):
        row = rows[-1]
        rows.append((row << 2) ^ ((row << 1) | row))

    def bit(t, x):
        return 0 if x < -t else (rows[t] >> (x + t)) & 1

    packet = sum((bit(young, x) ^ bit(old, x)) << (old + x)
                 for x in range(-old, old + 1))
    masks = {x: 1 << (x + old) if abs(x) <= old else 0
             for x in range(-horizon, horizon + 1)}
    observed = []
    center = []
    for t in range(horizon + 1):
        observed.append(masks[0])
        center.append(bit(young + t, 0) ^ bit(old + t, 0))
        assert (masks[0] & packet).bit_count() % 2 == center[-1]
        width = horizon - t
        masks = {
            x: masks[x-1] ^ (0 if bit(young+t, x+1) else masks[x])
                          ^ (0 if bit(old+t, x) else masks[x+1])
            for x in range(1-width, width)
        }
    return old, packet, observed, center


def rank(rows):
    basis = {}
    for row in rows:
        while row:
            pivot = row.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = row
                break
            row ^= basis[pivot]
    return len(basis)


def check(i, j, taps, kernel_sites, expected_ranks):
    horizon = max(taps)
    old, packet, observations_, center = observations(i, j, horizon)
    combined = 0
    for t in taps:
        combined ^= observations_[t]
    assert combined == 1
    assert sum(center[t] for t in taps) % 2 == 1
    kernel_vector = sum(1 << (x+old) for x in kernel_sites)
    assert kernel_vector & 1 and (kernel_vector & packet) == kernel_vector
    assert all((obs & kernel_vector).bit_count() % 2 == 0 for obs in observations_[:-1])
    for last, expected in expected_ranks.items():
        rows = observations_[:last+1]
        full = rank(rows)
        east = rank([r >> (old+1) for r in rows])
        assert (full, east, full-east) == expected
        print(f'({i},{j}) through {last}: full {full}, east {east}, west-only {full-east}')
    print(f'Isolates {-old} at {horizon}; dual trial sites {kernel_sites}.')


if __name__ == '__main__':
    check(1, 3, [5,7,8,9,10,16], [-9,-5,-4,-2,2,7],
          {9:(10,2,8), 15:(12,3,9), 16:(13,3,10)})
    check(2, 4, [2,3,4,7,9,10,13,14,15,16,17,18], [-17,-16,6],
          {17:(18,4,14), 18:(19,4,15)})
    studies = Path(__file__).resolve().parents[1]
    runpy.run_path(str(studies / 'rule30-012/controls.py'), run_name='__main__')
    runpy.run_path(str(studies / 'rule30-010/controls.py'), run_name='__main__')
    old = runpy.run_path(str(studies / 'rule30-003/witnesses.py'))
    old['singleton_neighborhoods']()
    old['cycle']()
    print('Earlier paired-neighbor singleton cancellation and periodic ether controls passed.')
