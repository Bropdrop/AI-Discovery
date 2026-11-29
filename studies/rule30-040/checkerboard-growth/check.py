"""Reproduce the finite construction, the singleton example and the right-edge clock."""

import argparse


def step(row):
    return (row << 2) ^ ((row << 1) | row)


def inverse(word):
    east, farther_east = 0, 0
    previous = []
    for output in word:
        old = output ^ (east | farther_east)
        previous.append(old)
        east, farther_east = old, east
    return previous


def seed_for(gains):
    if gains < 1:
        raise ValueError("Choose a positive number of gains")
    word = [1, 0, 0, 0, 1]
    for _ in range(gains - 1):
        word = inverse(word) + [0, 0, 1]
        assert word[-5:] == [1, 0, 0, 0, 1]
    assert len(word) == 3 * gains + 2
    row = 1
    for offset, value in enumerate(word):
        row |= value << (len(word) - offset)
    return row


def bit(row, left, site):
    return (row >> (site - left)) & 1 if site >= left else 0


def width(row, left, endpoint):
    n = 0
    while bit(row, left, endpoint - n) == (n % 2 == 0):
        n += 1
    return n


def following_word(row, left, endpoint):
    return "".join(str(bit(row, left, endpoint + i)) for i in range(1, 6))


def finite_example(gains):
    root = -2 - 4 * gains
    seed = seed_for(gains)
    row = seed
    for k in range(gains + 1):
        endpoint = root + 4 * k
        assert width(row, root - k, endpoint) == 2 + 3 * k
        if k < gains:
            assert following_word(row, root - k, endpoint) == "10001"
            row = step(row)
    assert endpoint == -2
    print(f"Finite seed {seed:#x} with its low bit at {root}")
    print(f"{gains} four-site gains, terminal width {2 + 3 * gains} at -2")


def singleton_example():
    history = {
        5140: (-16, 2, "10001"),
        5141: (-12, 5, "10001"),
        5142: (-8, 8, "10001"),
        5143: (-4, 11, "100"),
        5144: (-2, 12, ""),
    }
    row = 1
    for age in range(5160):
        if age in history:
            endpoint, length, word = history[age]
            assert width(row, -age, endpoint) == length
            assert following_word(row, -age, endpoint).startswith(word)
            print(f"Singleton age {age}, endpoint {endpoint}, width {length}")
        if age == 5159:
            assert bit(row, -age, 2) == bit(row, -age, 3) == 1
            print("Singleton age 5159, sites 2 and 3 both black")
        row = step(row)

    right = 1
    cycle = []
    while right not in cycle:
        cycle.append(right)
        right = (right ^ ((right << 1) | (right << 2))) & 63
    assert right == 1 and cycle == [1, 7, 25, 47, 17, 55, 9, 63]
    assert all(((value >> 2) & 15) != 5 for value in cycle)
    print("Six rightmost singleton bits, low bit at the edge", cycle)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--gains", type=int, default=8)
    args = parser.parse_args()
    finite_example(args.gains)
    singleton_example()
