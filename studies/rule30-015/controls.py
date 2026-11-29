"""Exact row-space ranks for the two preserved controls, without enumerating schedules."""

from pathlib import Path
import subprocess
import sys


def basis(rows):
    pivots = {}
    for row in rows:
        while row:
            index = row.bit_length() - 1
            if index not in pivots:
                pivots[index] = row
                break
            row ^= pivots[index]
    return list(pivots.values())


def examine(i, j):
    a, b = 2**i + 1, 2**j + 1
    # Compute precisely the cone ending at the first possible edge observation, tick b.
    pattern = [1]
    for _ in range(2*b):
        old = pattern[-1]
        pattern.append((old << 2) ^ ((old << 1) | old))

    def value(t, x):
        return 0 if x < -t else (pattern[t] >> (x+t)) & 1

    def bit(x):
        return 1 << (x+b)

    def step_space(rows, t, allow_switch):
        candidates = [bit(0)]
        for row in rows:
            image = 0
            while row:
                low = row & -row
                x = low.bit_length() - 1 - b
                row ^= low
                image ^= bit(x-1)
                if not value(a+t, x+1):
                    image ^= bit(x)
                if not value(b+t, x):
                    image ^= bit(x+1)
                if allow_switch:
                    # An independently selectable local coefficient change, multiplied
                    # by the trial at this bond, is visible to this future row.
                    difference = 0
                    if value(a+t, x+1) ^ value(b+t, x+1):
                        difference ^= bit(x)
                    if value(a+t, x) ^ value(b+t, x):
                        difference ^= bit(x+1)
                    candidates.append(difference)
            candidates.append(image)
        return basis(candidates)

    results = []
    for allowed in (False, True):
        rows = [bit(0)]
        for t in reversed(range(b)):
            rows = step_space(rows, t, allowed)
        results.append((len(rows), len(basis([*rows, bit(-b)])) == len(rows)))
    return results


if __name__ == '__main__':
    for i, j, expected in [(1, 3, [(10, False), (16, True)]),
                           (2, 4, [(18, False), (33, True)])]:
        result = examine(i, j)
        assert result == expected
        print(f'({i},{j}), horizon {2**j+1}, (rank, isolates western edge): {result}', flush=True)
    controls = Path(__file__).resolve().parents[1] / 'rule30-014/controls.py'
    subprocess.run([sys.executable, str(controls)], cwd=controls.parent, check=True)
