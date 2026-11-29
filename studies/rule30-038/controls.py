"""Reproduce the eight-site reset certificates, with a free eastern input."""

from pathlib import Path
import re


WIDTH = 8
MASK = (1 << WIDTH) - 1


def image(states, center):
    return {
        (((row << 1) | center) ^ (row | (row >> 1) | (exterior << (WIDTH - 1)))) & MASK
        for row in states
        for exterior in (0, 1)
    }


def white_interval_then_black(states):
    for _ in range(10):
        states = image(states, 0)
    while True:
        next_states = states | image(states, 0)
        if next_states == states:
            return states, image(states, 1)
        states = next_states


def packed(states):
    return sum(1 << state for state in states)


def main():
    lean = Path(__file__).with_name('Sparse.lean').read_text()
    constants = dict(re.findall(r'private def (env[12]|after[12]) : Nat := (0x[0-9a-f]+)', lean))
    first, after_first = white_interval_then_black(set(range(256)))
    second, after_second = white_interval_then_black(after_first)
    for name, states in zip(('env1', 'after1', 'env2', 'after2'), (first, after_first, second, after_second)):
        assert packed(states) == int(constants[name], 16), name
        print(f'{name} contains {len(states)} distinct eight-site prefixes')
    assert {state & 7 for state in after_second} == {4}
    print('Every surviving prefix reads 001 from west to east.')

    # Genuine right half with initially occupied sites 3, 4, 5. Its support
    # stays finite at each age. The center supplies the left input to site 1.
    row = 28
    for t in range(21):
        row = ((row << 1) | int(t % 10 == 0)) ^ (row | (row >> 1))
    assert row & 7 == 2
    print('The nine-white control instead reads 010 at age 21.')


if __name__ == '__main__':
    main()
