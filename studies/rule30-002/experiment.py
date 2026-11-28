"""Independent, finite diagnostics for the RULE30-002 identities (standard library)."""
import itertools
import json


def step(row):
    # Bit i at time t denotes spatial position i-t. Both exteriors are white.
    return (row << 2) ^ ((row << 1) | row)


def bit(row, t, i):
    return (row >> (t + i)) & 1 if t + i >= 0 else 0


def closed_parity(row, following, t):
    tomorrow = following & ((1 << (t + 2)) - 1)
    ends = row & ~(row >> 1) & ((1 << t) - 1)
    return (tomorrow.bit_count() + ends.bit_count()) % 2


def degree_threshold(bits, d):
    # The numerator may absorb coefficients 0..d. For each nonzero B,
    # find the first nonzero higher coefficient of B*trace, without division.
    largest = 0
    seq = sum(v << i for i, v in enumerate(bits))
    for denominator in range(1, 1 << (d + 1)):
        product = 0
        for j in range(d + 1):
            if denominator & (1 << j):
                product ^= seq << j
        tail = (product >> (d + 1)) & ((1 << (len(bits) - d - 1)) - 1)
        assert tail
        first_bad = d + (tail & -tail).bit_length()
        largest = max(largest, first_bad + 1)
    return largest


def forced_errors(word, length):
    row = word[0]
    errors = []
    for t in range(length):
        proposed = word[(t + 1) % len(word)]
        natural = step(row)
        following = (natural & ~(1 << (t + 1))) | (proposed << (t + 1))
        error = closed_parity(row, following, t) ^ (
            (1 - bit(row, t, 0)) & bit(row, t, 1))
        assert error == (proposed ^ bit(natural, t + 1, 0))
        errors.append(error)
        row = following
    return errors


def run():
    row = 1
    center, parity, right, bonds = [], [], [], []
    for t in range(320):
        following = step(row)
        c = bit(row, t, 0)
        m = closed_parity(row, following, t)
        assert m == ((1 - c) & bit(row, t, 1))
        right.append(bit(row, t, 1))
        bonds.append((1 - right[-1]) & bit(row, t, 2))
        center.append(c)
        parity.append(m)
        row = following

    block_checks = 0
    for a in range(100):
        for width in range(65):
            assert right[a] ^ right[a + width] == (
                sum(center[a:a + width]) + sum(bonds[a:a + width])) % 2
            block_checks += 1

    # Test all candidate words of up to nine letters whose first bit is black.
    # The prefix diagnostic compares independently simulated forced and free rows.
    count = 0
    for size in range(1, 10):
        for rest in itertools.product((0, 1), repeat=size - 1):
            word = (1,) + rest
            errors = forced_errors(word, 64)
            first = next((i for i, v in enumerate(errors) if v), None)
            mismatch = next((i for i in range(1, 65) if center[i] != word[i % size]), None)
            assert (first + 1 if first is not None else None) == mismatch
            count += 1

    for n in range(96):
        errors = forced_errors(center[:n + 1] + [1 - center[n + 1]], n + 1)
        assert errors == [0] * n + [1]

    # Enumerate every weight on an 8-site ring for the adjoint-wave identity.
    # This tests the algebra only. The seed simulation above uses the infinite line.
    kernels = {}
    for k in range(4):
        count_zero = 0
        for word in itertools.product((0, 1), repeat=8):
            u = word
            for _ in range(2**k):
                u = tuple(u[(j - 1) % 8] ^ u[(j + 1) % 8] for j in range(8))
            half = 2**k
            assert u == tuple(word[(j - half) % 8] ^ word[(j + half) % 8] for j in range(8))
            count_zero += not any(u)
        kernels[k] = count_zero

    exclusions = {}
    for start in (0, 13, 91):
        exclusions[start] = {
            d: [degree_threshold(trace[start:], d) for trace in (center, parity)]
            for d in range(7)}
        for d, lengths in exclusions[start].items():
            assert min(lengths) <= start + 2 * (d + 1 + 3**d) + d + 1
    return {"seed_ticks": len(center), "temporal_cut_windows": block_checks, "pure_words_checked": count,
            "prescribed_first_defect_ticks": [0, 95], "eight_site_kernel_counts": kernels,
            "first_separating_lengths_center_then_left": exclusions}


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
