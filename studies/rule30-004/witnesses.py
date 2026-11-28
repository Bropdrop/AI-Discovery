"""Small independent checks of the four-readout certificate and control cases."""
from itertools import combinations, product
import json


def readings(live, last):
    live = set(live)
    bits = []
    for _ in range(last + 1):
        bits.append(int(0 in live))
        sites = {i + d for i in live for d in (-1, 0, 1)}
        live = {i for i in sites if (i - 1 in live) ^ (i in live or i + 1 in live)}
    return ''.join(map(str, bits))


def matching(word, budget):
    n = len(word) - 1
    return [s for k in range(budget + 1)
            for s in combinations(range(-n, n + 1), k)
            if readings(s, n) == word]


def main():
    prefix = '1011'
    survivors = matching(prefix, 3)
    assert survivors == [(-1, 0, 1), (-1, 0, 2)]
    witness = (-4, -1, 0, 1)
    assert readings(witness, 4) == '10110' and not matching('10110', 3)
    assert readings((-2, -1, 0), 3) == '1010'
    assert readings((-1, 0, 1), 4) == '10111'
    # Exhaust both branches of each input of the physical rule.
    assert sum(1 << ((l << 2) | (c << 1) | r) for l, c, r in product((0, 1), repeat=3)
               if l ^ (c | r)) == 30
    print(json.dumps({'four_readouts': prefix, 'budget_three_rows': survivors,
                      'three_readout_spurious_row': [-2, -1, 0],
                      'period_five_word': '10110', 'age_one_real_prefix': '10111',
                      'budget_three_matches_five_readouts': 0,
                      'four_black_witness': witness}, indent=2))


if __name__ == '__main__':
    main()
