"""Reproduce the fixed singleton readings. Bit zero is the western edge at each tick."""
def word(row, age, left, length):
    return ''.join(str((row >> (age + x)) & 1) for x in range(left, left + length))


def width(row, age, right):
    length = 0
    while right - length >= -age and ((row >> (age + right - length)) & 1) == (1 - length % 2):
        length += 1
    return length


def main():
    checks = {
        1536: (-9, '11001'), 1537: (-6, '11000111100'),
        6840: (-9, '10001'), 6841: (-6, '11000111100'),
        7220: (-13, '10001'), 7221: (-9, '10001'), 7222: (-5, '10001'),
    }
    patches = {7220: (-14, 1), 7221: (-10, 4), 7222: (-6, 7), 7223: (-2, 10)}
    row = 1
    for age in range(7224):
        if age in checks:
            left, expected = checks[age]
            actual = word(row, age, left, len(expected))
            assert actual == expected, (age, left, actual, expected)
            print(f'age {age}, sites {left} through {left+len(expected)-1}, west to east {actual}')
        if age in patches:
            right, expected = patches[age]
            actual = width(row, age, right)
            assert actual == expected, (age, right, actual, expected)
            print(f'age {age}, endpoint {right}, exact width {actual}')
        row = (row << 2) ^ ((row << 1) | row)


if __name__ == '__main__':
    main()
