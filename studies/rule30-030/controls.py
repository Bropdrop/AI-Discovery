"""Compare physical quadratic emissions in the second band with its sparse boundary readout."""


def step(row):
    """Rule 30 in physical coordinates with east in the high bits."""
    return (row << 1) ^ (row | (row >> 1))


def masks(width):
    """Store the temporal coefficient polynomial F_n as the bits of an integer."""
    polynomials = [0, 1]
    for _ in range(1, width):
        recent = polynomials[-1]
        polynomials.append(recent ^ (recent << 1) ^ polynomials[-2])
    return polynomials


def boundary_pair(row, origin, radius):
    return ((row >> (origin - radius)) ^ (row >> (origin + radius))) & 1


def control(power, base, expected):
    width = power * base
    exponent = power.bit_length() - 1
    assert power == 1 << exponent
    start = 18 + width
    band_start = start + power
    origin = start + 2 * power + 2
    row = 1 << origin
    for _ in range(band_start):
        row = step(row)
    polynomials = masks(width)
    samples = {1 << j for j in range(exponent)}
    sparse = boundary_pair(row, origin, power + 1)
    if (exponent + 1) % 2:
        sparse ^= boundary_pair(row, origin, power)
    physical = terms = 0
    for offset in range(power):
        elapsed = power + offset
        if offset in samples:
            sparse ^= boundary_pair(row, origin, power + offset)
        bonds = row & (row >> 1)
        for x in range(-elapsed, elapsed + 1):
            coefficient = (polynomials[width - abs(x)] >> elapsed) & 1
            contribution = coefficient & ((bonds >> (origin + x)) & 1)
            physical ^= contribution
            terms += contribution
        row = step(row)
    sparse ^= boundary_pair(row, origin, power)
    assert physical == sparse == expected, (width, physical, sparse, expected)
    print(f"p={power} D={base} d={width} weighted_black_bonds={terms} "
          f"physical_parity={physical} sparse_parity={sparse}")


if __name__ == "__main__":
    for power, base, expected in ((8, 3, 1), (8, 9, 0), (256, 3, 0), (256, 9, 0), (256, 15, 1)):
        control(power, base, expected)
