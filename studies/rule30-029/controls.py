"""Independent finite controls for the two-snapshot decoder and three genuine source cones."""


def step(row):
    """Rule 30 with bit positions increasing from west to east."""
    return (row << 1) ^ (row | (row >> 1))


def bonds(row):
    return row & (row >> 1)


def bit(row, index):
    return (row >> index) & 1


def decode(now, later, lo, hi):
    """Recover [lo, hi] using the two zero cells beyond the known right edge."""
    east = far_east = recovered = 0
    for x in range(hi, lo - 1, -1):
        if east:
            value = bit(now, x)
        elif far_east:
            value = 1 ^ bit(later, x + 1)
        else:
            value = bit(now, x - 1) ^ bit(later, x)
        recovered |= value << x
        east, far_east = value, east
    return recovered


def singleton(age, origin):
    row = 1 << origin
    for _ in range(age):
        row = step(row)
    return row


def check_decoder(age):
    origin = age + 4
    actual = singleton(age, origin)
    following = step(actual)
    predicted = decode(bonds(actual), bonds(following), origin - age, origin + age)
    assert predicted == actual
    predicted_bonds = bonds(step(step(predicted)))
    actual_bonds = bonds(step(following))
    assert predicted_bonds == actual_bonds
    print(f"restart={age} decoded_row_matches=True "
          f"next_bonds_match=True next_black_bonds={actual_bonds.bit_count()}")


def cone_control(width, power):
    """Apply the defining response recurrence to the whole outer width.

    Each integer packs an entire time column. Only genuine adjacent-black
    pairs from the translated cone feed the recurrence. The calculation uses
    neither a reduction to a smaller cone nor a formula in center samples.
    """
    start = 18 + width + 2 * power
    stop = start + power
    origin = stop + 1
    row = singleton(start, origin)
    sources = []
    for s in range(power):
        local = (bonds(row) >> (origin - s)) & ((1 << (2 * s + 1)) - 1)
        sources.append(local << (power - s))
        row = step(row)

    def input_column(radius):
        if radius >= power:
            return 0
        word = 0
        for s in range(radius, power):
            left = bit(sources[s], power - radius)
            value = left if radius == 0 else left ^ bit(sources[s], power + radius)
            word |= value << s
        return word << (2 * power)

    previous, current = 0, input_column(0)
    for n in range(1, width):
        previous, current = current, (current >> 1) ^ current ^ previous ^ input_column(n)
    actual = current & 1
    print(f"width={width} inner_start={start} terminal_age={stop} "
          f"genuine_bond_events={sum(row.bit_count() for row in sources)} outer_response={actual}")
    assert actual == 0


if __name__ == "__main__":
    for restart in (530, 1298):
        check_decoder(restart)
    for width, power in ((5376, 256), (4608, 512), (3072, 1024)):
        cone_control(width, power)
