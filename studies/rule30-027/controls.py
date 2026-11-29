"""Evaluate the seam from diagonal masks, and the core from its own driven field."""


def coefficients(index):
    """Bit j is the coefficient of X^j in A_index or A_(index+1)."""
    previous, current = 1, 1
    for _ in range(index):
        previous, current = current, current ^ previous ^ (previous << 1)
    return previous, current


def control(width, offsets):
    start = width + 18
    end = start + width
    origin = end + 2
    row = 1 << origin
    driven = 0
    inner_window = 1 << origin
    kernel, successor = coefficients(width - 2)
    seam_terms = [0, 0]
    core_bits = []
    for age in range(end + 1):
        elapsed = age - start
        if elapsed >= 0:
            if elapsed in offsets:
                core_bits.append((driven >> origin) & 1)
            for j, (mask, depth) in enumerate(((successor, width + 17),
                                               (kernel ^ (kernel << 1), width + 18))):
                if (mask >> elapsed) & 1:
                    radius = age - depth
                    east = (row >> (origin + radius)) & 1
                    west = (row >> (origin - radius)) & 1
                    seam_terms[j] ^= east ^ west
            true_source = row & (row >> 1)
            driven = (driven << 1) ^ driven ^ (driven >> 1) ^ (true_source & inner_window)
            inner_window = (inner_window << 1) | inner_window | (inner_window >> 1)
        row = (row << 1) ^ (row | (row >> 1))
    return seam_terms, core_bits


for width, offsets, expected in [
    (512, [0, 512], (1, 0)),
    (1280, list(range(0, 1281, 256)), (0, 0)),
]:
    terms, bits = control(width, offsets)
    seam, core = terms[0] ^ terms[1], sum(bits) % 2
    assert (seam, core) == expected
    print(f"d={width} seam_terms={terms} core_samples={bits} seam={seam} core={core}")
