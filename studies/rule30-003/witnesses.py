"""Independent arithmetic checks for the two explicit local witnesses."""
import itertools
import json


def local(left, center, right):
    return left ^ (center | right)


def singleton_neighborhoods():
    row = {0}
    observations = {}
    for t in range(12):
        if t in (6, 7, 10, 11):
            observations[t] = [int(i in row) for i in (-1, 0, 1)]
        row = {i for i in range(-t-1, t+2) if local(i-1 in row, i in row, i+1 in row)}
    assert observations[6] == [0, 0, 0] and observations[10] == [1, 0, 1]
    assert observations[7][1] == observations[11][1] == 0
    return observations


def cycle():
    # Periodic spatial extension to the whole line, coordinate zero at bit zero.
    words = [95, 64, 97, 50]
    trace = []
    for j, word in enumerate(words):
        cells = [(word >> i) & 1 for i in range(7)]
        successor = sum(local(cells[(i-1) % 7], cells[i], cells[(i+1) % 7]) << i
                        for i in range(7))
        assert successor == words[(j+1) % 4]
        difference = word ^ words[(j+2) % 4]
        left, middle, right = ((difference >> (i % 7)) & 1 for i in (-1, 0, 1))
        assert middle == 0 and right == 1 and left == 1-cells[0]
        trace.append([word, cells[0], left, middle, right])
    return trace


def main():
    for l, c, r, d, e, f in itertools.product((0, 1), repeat=6):
        value = local(l, c, r) ^ local(l ^ d, c ^ e, r ^ f)
        assert value == d ^ ((1-r) & e) ^ ((1-c) & f) ^ (e & f)
    print(json.dumps({"local_truth_table_rows": 64, "singleton_triples": singleton_neighborhoods(),
                      "ether_cycle_word_center_and_lag_two_differences": cycle()}, indent=2))


if __name__ == "__main__":
    main()
