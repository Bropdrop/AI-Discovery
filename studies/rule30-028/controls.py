"""Compute the two preserved core parities by descending the coefficient tree."""


def check(width):
    age = 18 + width
    origin = age + width
    row = 1 << origin
    for _ in range(age):
        row = (row << 1) ^ (row | (row >> 1))
    ordered = ((row >> (origin - width)) & 1, (row >> (origin + width)) & 1)
    assert ordered == (1, 0)
    sources = []
    for _ in range(width):
        sources.append(row & (row >> 1))
        row = (row << 1) ^ (row | (row >> 1))

    def read(n, s, side, a, b):
        if not (a or b) or n > width or s >= width:
            return 0
        if side == 1:
            h = width - n
            if not a or h > s or h + s >= width:
                return 0
            bits = sources[s]
            result = (bits >> (origin + h)) & 1
            if h:
                result ^= (bits >> (origin - h)) & 1
            return result
        half = side // 2
        return (
            read(n, s, half, a, a ^ b)
            ^ read(n, s + half, half, a, 0)
            ^ read(n + half, s, half, a ^ b, b)
            ^ read(n + half, s + half, half, 0, b)
        )

    result = read(0, 0, 1 << width.bit_length(), 0, 1)
    assert result == 0
    print(f"width {width}: ordered boundary {ordered}, recursive true-source core {result}")


if __name__ == "__main__":
    check(512)
    check(1280)
