"""Reconstruct the budget-five graph and validate the Lean table by its semantics."""
import argparse
from collections import deque
from itertools import combinations
from math import comb
import json
from pathlib import Path
import re


def window(seed, radius):
    # Spatial bit 0 means site -radius. The surviving cone shrinks from both ends.
    row = sum(1 << site for site in seed)
    word = 0
    for offset in range(radius, -1, -1):
        word = 2 * word + ((row >> offset) & 1)
        row ^= (row >> 1) | (row >> 2)
    return word


def graph(budget, radius):
    witnesses = {}
    for n in range(budget + 1):
        for seed in combinations(range(2 * radius + 1), n):
            word = window(seed, radius)
            witnesses.setdefault(word, tuple(i - radius for i in seed))
    vertices = 1 << radius
    outgoing = [set() for _ in range(vertices)]
    incoming = [set() for _ in range(vertices)]
    for w in witnesses:
        if w == 0:
            continue
        a, b = w >> 1, w % vertices
        outgoing[a].add(b)
        incoming[b].add(a)
    return witnesses, outgoing, incoming


def potential(outgoing, incoming, radius):
    remaining = list(map(len, outgoing))
    queue = deque(v for v, degree in enumerate(remaining) if degree == 0)
    ranks = [0] * len(remaining)
    while queue:
        v = queue.popleft()
        for p in incoming[v]:
            ranks[p] = max(ranks[p], ranks[v] + (p >> (radius - 1)))
            remaining[p] -= 1
            if remaining[p] == 0:
                queue.append(p)
    live = {v for v, degree in enumerate(remaining) if degree > 0}
    return ranks, live


def obstruction(outgoing, live, radius, witnesses):
    vertices = []
    where = {}
    v = min(live)
    while v not in where:
        where[v] = len(vertices)
        vertices.append(v)
        v = min(outgoing[v] & live)
    cycle = vertices[where[v]:]
    edges = [(u << 1) | (v & 1) for u, v in zip(cycle, cycle[1:] + cycle[:1])]
    assert any(w >> radius for w in edges)
    return [{"readings": format(w, f"0{radius + 1}b"), "seed": witnesses[w]} for w in edges]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--source", type=Path, default=Path(__file__).with_name("Rule30Submission.lean"))
    args = parser.parse_args()
    receipt = {}
    for r in (13, 14):
        words, outgoing, incoming = graph(5, r)
        rank, live = potential(outgoing, incoming, r)
        row = {"budget": 5, "readings_per_edge": r + 1, "vertices": 1 << r,
               "seeds": sum(comb(2*r + 1, n) for n in range(6)), "distinct_edges": len(words)}
        if live:
            row["obstructing_cycle"] = obstruction(outgoing, live, r, words)
        else:
            assert max(rank) == 5
            assert all(rank[w >> 1] >= (w >> r) + rank[w % (1 << r)] for w in words)
            source = args.source.read_text().split("private def packedRanks", 1)[1].split("private def score5", 1)[0]
            chunks = [int(x, 16) for x in re.findall(r"0x[0-9a-f]+", source)]
            assert len(chunks) == 16
            assert all(((chunks[i // 1024] >> (3*(i % 1024))) & 7) == v for i, v in enumerate(rank))
            row.update(maximum_rank=max(rank), verified_every_edge=True, lean_lookup_identical=True)
        receipt[str(r + 1)] = row
    print(json.dumps(receipt, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
