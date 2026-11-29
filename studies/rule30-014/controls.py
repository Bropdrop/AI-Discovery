"""Rerun bounded historical counterexamples, followed by two local clock checks."""

from pathlib import Path
import hashlib
import subprocess
import sys


def check_clocks():
    # Predecessor counterexample at j=6 requires rows only through age 74.
    rows = [1]
    for _ in range(74):
        row = rows[-1]
        rows.append(row ^ ((row << 1) | (row << 2)))

    depth = next(h for h in range(1, 17) if (rows[64] >> h) & 1)
    assert depth == 15 and (rows[64] >> 16) & 1 == 0
    gates = [(rows[65+s] >> (2*s)) & 1 for s in range(1, 10)]
    assert gates == [0]*8 + [1]
    print('At exponent 6 the first contact is open at s=8. The next gate closes at s=9.')

    phases = [[(rows[b+s] >> (2+s)) & 1 for s in range(4)] for b in range(8)]
    assert [b for b in range(8) if all(phases[b][:3])] == [5]
    assert not any(all(bits) for bits in phases)
    print('Three closed ticks occur exactly in phase 5 modulo 8. No phase gives four.')


if __name__ == '__main__':
    studies = Path(__file__).resolve().parents[1]
    controls = [
        'rule30-004/witnesses.py', 'rule30-005/check_examples.py',
        'rule30-006-transfer/controls.py', 'rule30-007/controls.py',
        'rule30-008/controls.py', 'rule30-009/controls.py',
        'rule30-009-refinement/frame_controls.py', 'rule30-009-collective/controls.py',
        'rule30-009-scaling/check_cross.py', 'rule30-013/controls.py',
    ]
    for name in controls:
        path = studies / name
        output = subprocess.check_output([sys.executable, str(path)], cwd=path.parent)
        print(name, 'passed, output SHA-256', hashlib.sha256(output).hexdigest())
        if name == 'rule30-013/controls.py':
            print(output.decode(), end='')
    check_clocks()
