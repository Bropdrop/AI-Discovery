"""Finite search for the uniform masked-window obstruction proved in Rigidity.lean."""
from argparse import ArgumentParser
from itertools import combinations
import json


def graph(budget, length):
    # At N ticks, the center and site 1 see precisely a subset of [-N+1,N].
    # Pack the row with padding on both sides to avoid artificial edge effects.
    offset = 2 * length
    observed = set()
    for size in range(min(budget, 2 * length) + 1):
        for live in combinations(range(1 - length, length + 1), size):
            row = sum(1 << (offset + site) for site in live)
            word = []
            for _ in range(length):
                center = (row >> offset) & 1
                right = (row >> (offset + 1)) & 1
                word.append((center, center | right))
                row = (row << 1) ^ (row | (row >> 1))
            observed.add(tuple(word))
    return observed


def certificate(budget, length):
    words = graph(budget, length)
    # Start after an allowed window beginning with a black center. The theorem
    # forbids continuation across all N subsequent window starts for some N.
    reachable = {w[1:] for w in words if w[0][0]}
    successors = {}
    for w in words:
        successors.setdefault(w[:-1], set()).add(w[1:])
    sizes = [len(reachable)]
    for _ in range(length):
        reachable = {v for u in reachable for v in successors.get(u, ())}
        sizes.append(len(reachable))
    return {'budget': budget, 'ticks_per_window': length, 'edge_words': len(words),
            'reachable_counts': sizes, 'certified': not reachable}


def search(budget):
    length = 2 * budget + 1
    while True:
        result = certificate(budget, length)
        if result['certified']:
            return result
        length += 1


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--budget', type=int)
    parser.add_argument('--length', type=int)
    args = parser.parse_args()
    if args.budget is not None and args.budget < 0:
        parser.error('budget must be nonnegative')
    if args.length is not None and (args.length < 1 or args.budget is None):
        parser.error('a positive length requires an explicit budget')
    if args.budget is None:
        # Small controls only. The universal proof does not depend on enumeration.
        results = [certificate(0, 1), certificate(1, 2), search(1)]
        assert [r['certified'] for r in results] == [True, False, True]
    else:
        results = certificate(args.budget, args.length) if args.length else search(args.budget)
    print(json.dumps(results, indent=2))
