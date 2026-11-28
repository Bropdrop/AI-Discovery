"""Compare filtered responses by direct spacetime evolution on the light cone."""

CUTOFF = 8
LAG = 2
STRIDE = 16
SAMPLES = range(3)
LAST_AGE = (len(SAMPLES) + 1) * STRIDE + 1


def additive(row):
    return {x - 1 for x in row} ^ row ^ {x + 1 for x in row}


def trace(depth, synthetic):
    row = {0}
    packet = set()
    readings = []
    for age in range(LAST_AGE + 1):
        readings.append(int(0 in packet))
        bonds = {x for x in row if x + 1 in row}
        packet = additive(packet)
        site = depth - age
        fires = age % 2 == 1 if synthetic else site in bonds
        if age >= CUTOFF and fires:
            packet ^= {site}
        row = additive(row) ^ bonds
    return readings


def filtered(readings, sample):
    t = STRIDE * (sample + 1) + 1 - LAG
    return readings[t] ^ readings[t + LAG] ^ readings[t + STRIDE] ^ readings[t + STRIDE + LAG]


# Both words fire on odd ticks. Only the depth-three word is a genuine bond.
for depth, synthetic, expected in [(3, False, [0, 0, 0]), (2, True, [1, 1, 0])]:
    readings = trace(depth, synthetic)
    actual = [filtered(readings, n) for n in SAMPLES]
    assert actual == expected, (depth, actual)
    print(f"depth={depth}, synthetic={synthetic}, response={actual}")
