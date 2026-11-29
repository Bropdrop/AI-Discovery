"""Direct singleton and independent driven-field evaluation of three temporal polynomials."""
def evaluate(width, offsets):
    start = 18 + width
    end = start + width
    # Room on either side for every radius-one update in this calculation.
    center = 1 << (end + 2)
    row = center
    driven = 0
    centers, sources = [], []
    for age in range(end + 1):
        if age - start in offsets:
            centers.append(int(bool(row & center)))
            sources.append(int(bool(driven & center)))
        emitted = row & (row >> 1)
        if age >= start:
            driven = (driven << 1) ^ driven ^ (driven >> 1) ^ emitted
        row = (row << 1) ^ (row | (row >> 1))
    return centers, sources


# C_(2^k) = X^(2^k)+1. C_(5*256) = C_5(X)^256, C_5 = 1+X+...+X^5.
for width, offsets, expected in [
    (256, [0, 256], (0, 1)),
    (512, [0, 512], (1, 0)),
    (1280, list(range(0, 1281, 256)), (0, 1)),
]:
    centers, sources = evaluate(width, offsets)
    parity = sum(centers) % 2, sum(sources) % 2
    assert parity == expected
    print(f"d={width} t={18+width} center={centers} driven={sources} parities={parity}")
