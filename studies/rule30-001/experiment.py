"""Reproduce finite checks by running python3 experiment.py. Uses only the standard library."""
import hashlib
import json


def packed_rows(last):
    # In row t, bit j represents absolute position j-t.
    rows = [1]
    for _ in range(last):
        row = rows[-1]
        rows.append((row << 2) ^ ((row << 1) | row))
    return rows


def literal_check(rows, last):
    black = {0}
    for t, row in enumerate(rows[:last + 1]):
        assert {j - t for j in range(2 * t + 1) if (row >> j) & 1} == black
        black = {i for i in range(-t - 1, t + 2)
                 if ((i - 1 in black) ^ ((i in black) or (i + 1 in black)))}


def mul_mod(a, b, precision):
    product = 0
    while b:
        bit = b & -b
        product ^= a << (bit.bit_length() - 1)
        b ^= bit
    return product & ((1 << precision) - 1)


def fit_driver(center, precision):
    # In F2, S=x*C has leading term x. The coefficient of x^j in S^j is one.
    source = center << 1
    value, power, driver = 0, 1, 0
    for j in range(precision):
        if ((value ^ center) >> j) & 1:
            driver |= 1 << j
            value ^= power
        power = mul_mod(power, source, precision)
    assert (value ^ center) % (1 << precision) == 0
    return driver


def eval_driver(driver, source, precision):
    # Independent Horner evaluation at a longer precision than the fit.
    value = 0
    for bit in bin(driver)[2:]:
        value = mul_mod(value, source, precision) ^ int(bit)
    return value


def inverse_rank(source, precision, degree):
    # Columns are S^j and x*S^j, reduced modulo x^precision. A nonzero
    # null vector is exactly a truncated relation A(S) = x*B(S).
    pivots = {}
    power, mask = 1, (1 << precision) - 1
    for j in range(degree + 1):
        for column in [power, (power << 1) & mask]:
            while column:
                index = column.bit_length() - 1
                if index not in pivots:
                    pivots[index] = column
                    break
                column ^= pivots[index]
        power = mul_mod(power, source, precision)
    return len(pivots)


def independent_full_rank(bits, precision, degree):
    # Reconstruct the matrix by rows. Substitution x=2^16 turns each product
    # into ordinary integer multiplication without carries between its coefficients.
    # At this precision each convolution coefficient is at most 2048.
    source = [0] + bits[:precision - 1]

    def encode(values):
        packed = bytearray(2 * precision)
        packed[::2] = bytes(values)
        return int.from_bytes(packed, 'little')

    source_integer = encode(source)
    mask = (1 << (16 * precision)) - 1
    powers = [1] + [0] * (precision - 1)
    rows = [0] * precision
    for j in range(degree + 1):
        for n, value in enumerate(powers):
            if value:
                rows[n] |= 1 << (2*j)
                if n+1 < precision:
                    rows[n+1] |= 1 << (2*j+1)
        product = (encode(powers) * source_integer) & mask
        powers = [b & 1 for b in product.to_bytes(2 * precision, 'little')[::2]]
    basis = {}
    for vector in rows:
        while vector:
            low = vector & -vector
            if low not in basis:
                basis[low] = vector
                break
            vector ^= basis[low]
    return len(basis)


def main():
    rows = packed_rows(2047)
    literal_check(rows, 128)
    center = [(row >> t) & 1 for t, row in enumerate(rows)]
    assert center[:20] == [1,1,0,1,1,1,0,0,1,1,0,0,0,1,0,1,1,0,0,1]
    assert all(row & 2 for row in rows[1:])
    for t, (row, following) in enumerate(zip(rows, rows[1:])):
        future_left = (following & ((1 << (t+2))-1)).bit_count() % 2
        internal_ends = (row & ~(row >> 1) & ((1 << t)-1)).bit_count() % 2
        assert future_left ^ internal_ends == (1-center[t]) * ((row >> (t+1)) & 1)
    series = sum(bit << t for t, bit in enumerate(center))
    fits = []
    for n in [8, 16, 32, 64, 128, 256, 512, 1024]:
        driver = fit_driver(series, n)
        error = eval_driver(driver, series << 1, len(rows)) ^ series
        mismatch = (error & -error).bit_length() - 1
        assert mismatch >= n
        fits.append(dict(prefix=n, degree=driver.bit_length() - 1, first_failure=mismatch))

    rank_checks = []
    for degree in [4, 8, 16, 32, 64, 128, 256, 512]:
        precision = 4 * degree
        rank = inverse_rank(series << 1, precision, degree)
        assert rank == 2 * (degree + 1)
        rank_checks.append(dict(degree=degree, precision=precision, rank=rank))

    assert independent_full_rank(center, 2048, 512) == rank_checks[-1]['rank']

    # Check the finite disjunction in black_diagonal_window on actual rows.
    count = 0
    for n in range(2, 121):
        for p in range(1, n + 1):
            for j in range(min(12, p)):
                if (rows[n] >> j) & 1:
                    end = 2*n-j
                    assert (any(center[s] != center[s-p] for s in range(n, end+1)) or
                            any(not center[s] and
                                ((rows[s] >> (s+1)) ^ (rows[s-p] >> (s-p+1))) & 1
                                for s in range(n, end)))
                    count += 1
    print(json.dumps(dict(chronological_ascii_sha256=hashlib.sha256(
        ''.join(map(str, center)).encode('ascii')).hexdigest(),
        center_bits=len(rows), half_line_parity_steps=len(rows)-1, literal_rows=129, finite_window_checks=count,
        rational_inverse_rank=rank_checks, polynomial_driver_fits=fits), indent=2))


if __name__ == '__main__':
    main()
