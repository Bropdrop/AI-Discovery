"""Reproduce finite certificates using integer rows and deterministic F2 elimination."""
import json


def basis_add(basis, word, label):
    while word:
        p = word.bit_length() - 1
        if p not in basis:
            basis[p] = word, label
            return True
        old, chosen = basis[p]
        word ^= old
        label ^= chosen
    return False


def represent(basis, word):
    used = 0
    while word:
        p = word.bit_length() - 1
        if p not in basis:
            return None
        old, label = basis[p]
        word ^= old
        used ^= label
    return used


def indices(mask):
    return [i for i in range(mask.bit_length()) if mask >> i & 1]


def packed(bits):
    return sum(value << j for j, value in enumerate(bits))


def pivots(s, a, h, width):
    basis = {}
    return [j for j in range(width) if basis_add(basis, packed(s[a+j:a+j+h]), 0)]


def bm(bits):
    """Massey's binary shift-register update with an independent final residual check."""
    connection = previous = 1
    length, last = 0, -1
    reverse_prefix = 0
    jumps = []
    for i, bit in enumerate(bits):
        reverse_prefix = (reverse_prefix << 1) | bit
        if (connection & reverse_prefix).bit_count() % 2:
            old = connection
            connection ^= previous << (i - last)
            if 2 * length <= i:
                length, previous, last = i + 1 - length, old, i
                jumps.append([i, length])
    for i in range(length, len(bits)):
        assert sum(bits[i-j] for j in indices(connection)) % 2 == 0
    return dict(length=length, taps=indices(connection), jumps=jumps)


def spatial_controls():
    # The entire nineteen-bit strips evolve autonomously, opposite orientations.
    mask = 2**19 - 1
    west = east = 1
    strip = {}
    for t in range(531):
        if t in (274, 530):
            rev = int(f'{east:019b}'[::-1], 2)
            strip[t] = [west, rev]
        west = ((west << 2) ^ ((west << 1) | west)) & mask
        east = (east ^ ((east << 1) | (east << 2))) & mask
    assert strip[274] == strip[530] == [342547, 315254]
    pad = 1400
    row = 1 << pad
    special = {}
    for t in range(1299):
        if t in (274, 530, 786, 1298):
            special[t] = (row >> pad) & 1
        row = (row << 1) ^ (row | (row >> 1))
    assert list(special.values()) == [0, 0, 0, 1]
    # A direct pair of genuine source layers against the all-time proofs.
    linear = lambda z: (z << 1) ^ z ^ (z >> 1)
    row = 1 << pad
    rows = []
    for _ in range(3):
        rows.append(row)
        row = (row << 1) ^ (row | (row >> 1))
    sources = [v & (v >> 1) for v in rows]
    assert [indices(v) for v in sources] == [[], [pad-1, pad], [pad-2]]
    first, second = sources[1:]
    for k in range(60):
        first = linear(first)
        assert ((first ^ second) >> pad) & 1 == 0
        first, second = linear(first), linear(linear(second))
    return dict(edge_words=strip, actual_center_at_pivot_and_shifts=special,
                source_sites_at_ticks_0_to_2=[[], [-1, 0], [-2]],
                cancellation_control_odd_ages_checked=60)


def simultaneous_controls():
    # Sparse row reads suffice for these specified comparisons. The packed row
    # at age t represents sites -t through t with the west edge at bit zero.
    scales = (8, 9, 10, 11, 12, 13)
    ages = {m: (1 << m) + 18 for m in scales[:-1]}
    reads = {t + (1 << n) for t in ages.values() for n in scales}
    centers, spatial = {}, {}
    row = 1
    for t in range(max(reads) + 1):
        if t in reads:
            centers[t] = row >> t & 1
        if t in ages.values():
            spatial[t] = {n: ((row >> (t + (1 << n))) ^
                              (row >> (t - (1 << n)) if t >= (1 << n) else 0)) & 1
                          for n in scales}
        row = (row << 2) ^ ((row << 1) | row)
    def comparison(m, j, b):
        return centers[ages[m]+(1 << j)] ^ centers[ages[m]+(1 << b)]
    erased = [(10,11),(10,12),(11,12),(12,13)]
    assert all(comparison(m,m,n) == 0 for m,n in erased)
    def receipt(selected, ref):
        matrices = {key: [] for key in ('spatial','center','future')}
        for m in selected:
            S = [spatial[ages[m]][j] for j in selected]
            D = [comparison(m,j,ref) for j in selected]
            assert spatial[ages[m]][ref] == 0
            for key, bits in [('spatial',S),('center',D),('future',[x^y for x,y in zip(S,D)])]:
                matrices[key].append(packed(bits))
        ranks = {}
        for key, words in matrices.items():
            basis = {}
            for word in words:
                basis_add(basis, word, 0)
            ranks[key] = len(basis)
        assert ranks['spatial'] == len(selected) <= ranks['future'] + ranks['center']
        return dict(selected=selected, reference=ref, rows_packed=matrices, ranks=ranks)
    return dict(erased_smaller_pivot_comparisons=erased,
                samples=[receipt([8],10),receipt([8,9,10],11),receipt([10,11,12],13)])


def run():
    end = 112
    pad = 2 * end
    row = 1 << pad
    rows, bonds, history = [], [], [0]
    linear = lambda z: (z << 1) ^ z ^ (z >> 1)
    for _ in range(end + 1):
        rows.append(row)
        b = row & (row >> 1)
        bonds.append(b)
        history.append(linear(history[-1]) ^ b)
        row = (row << 1) ^ (row | (row >> 1))
    c = [(s >> pad) & 1 for s in rows]
    data = []
    source_streams = {}
    for q in (1, 2, 4, 8, 16):
        flux = []
        for t in range(len(c) - q):
            local = 0
            for b in bonds[t:t+q]:
                local = linear(local) ^ b
            v = ((history[t] >> (pad-q)) ^ (history[t] >> (pad+q)) ^ (local >> pad)) & 1
            assert v == c[t] ^ c[t+q]
            flux.append(v)
        source_streams[q] = flux
        basis, target, cert = {}, (1 << (q+1)) - 1, None
        for t in range(len(flux)-q):
            basis_add(basis, packed(flux[t:t+q+1]), 1 << t)
            label = represent(basis, target)
            if label is not None:
                cert = indices(label)
                break
        assert cert is not None
        assert all(sum(flux[t+j] for t in cert) % 2 for j in range(q+1))
        width = q + 1 + 1 + max(cert)
        cols = pivots(c, 0, q+1, width)
        assert len(cols) == q+1
        returned = None
        seen, parity = {}, 0
        for t in range(len(flux)-q+1):
            word = tuple(flux[t:t+q])
            if (word, 1-parity) in seen:
                start = seen[word, 1-parity]
                returned = [start, t-start]
                break
            seen[word, parity] = t
            parity ^= flux[t]
        data.append(dict(q=q, flux_offsets=cert, last_needed_center_tick=max(cert)+2*q,
                         independent_minor_rows=list(range(q+1)), independent_minor_columns=cols,
                         odd_return_start_and_length=returned))
    dyadic = {str(n):len(pivots(c, 0, n, n)) for n in (1,2,4,8,16,32)}
    distinguish = []
    for q, small in source_streams.items():
        for big_q, big in source_streams.items():
            if big_q <= q:
                continue
            ratio = big_q // q
            mismatch = next((t for t, v in enumerate(big) if v != small[t]), None)
            if mismatch is not None:
                parity = sum(small[mismatch + i*q] for i in range(1, ratio)) % 2
                assert parity == 1
            distinguish.append(dict(small_scale=q, large_scale=big_q, first_mismatch=mismatch))
    return dict(simultaneous=simultaneous_controls(), spatial=spatial_controls(), last_age=end, finite_source_stream_pairs=distinguish, leading_dyadic_ranks=dyadic, cones=data, finite_bm=bm(c))


if __name__ == '__main__':
    print(json.dumps(run(), indent=2))
