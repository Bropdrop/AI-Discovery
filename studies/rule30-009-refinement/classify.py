"""Exact per-depth classifier for the singleton's left diagonals."""
from __future__ import annotations

import argparse
import json
from dataclasses import dataclass


@dataclass(frozen=True)
class Trace:
    prefix: tuple[bool, ...]
    cycle: tuple[bool, ...]

    def at(self, tick: int) -> bool:
        if tick < len(self.prefix):
            return self.prefix[tick]
        return self.cycle[(tick - len(self.prefix)) % len(self.cycle)]


def extend(a: Trace, g: Trace, onset: int, period: int) -> tuple[Trace, int, int]:
    """The input onset and period are the exact joint clock of (a,g)."""
    x = [False]  # Every depth introduced here is strictly positive.

    def fill(last: int) -> None:
        while len(x) <= last:
            t = len(x) - 1
            x.append(a.at(t) ^ (g.at(t) or x[t]))

    fill(onset + period)
    mismatch = x[onset] != x[onset + period]
    first_reset = next((r for r in range(period) if g.at(onset + r)), None)
    new_onset = onset
    new_period = period
    if mismatch:
        if first_reset is None:
            new_period *= 2
        else:
            new_onset += first_reset + 1

    fill(new_onset + new_period - 1)
    cycle = tuple(x[new_onset:new_onset + new_period])
    # Every possible smaller least period divides this power of two.
    while len(cycle) > 1:
        half = len(cycle) // 2
        if cycle[:half] != cycle[half:]:
            break
        cycle = cycle[:half]
    individual = new_onset
    while individual and x[individual - 1] == x[individual - 1 + len(cycle)]:
        individual -= 1
    trace = Trace(tuple(x[:individual]), tuple(x[individual:individual + len(cycle)]))
    return trace, new_onset, new_period


def classify(depth: int) -> tuple[Trace, int, int]:
    if depth < 0:
        raise ValueError("depth must be nonnegative")
    a = Trace((), (True,))
    if depth == 0:
        return a, 0, 1
    g = Trace((False,), (True,))
    onset, period = 1, 1
    for _ in range(2, depth + 1):
        x, onset, period = extend(a, g, onset, period)
        a, g = g, x
    return g, onset, period


def control() -> None:
    # These tiny depths test both reset delay and genuine doubling against the
    # cellular update in the original horizontal coordinate system.
    rows = [{0}]
    for _ in range(20):
        row = rows[-1]
        rows.append({i for i in range(min(row) - 1, max(row) + 2)
                     if ((i - 1 in row) ^ (i in row or i + 1 in row))})
    for depth in range(8):
        trace, start, period = classify(depth)
        assert all(trace.at(t) == (depth - t in row) for t, row in enumerate(rows))
        assert len(trace.cycle) <= period and len(trace.prefix) <= start
    assert classify(2)[0] == Trace((False, True), (False,))
    assert len(classify(3)[0].cycle) == 2
    print("Small seed, reset and period-doubling controls passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("depth", nargs="?", type=int)
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    if args.self_test:
        control()
    if args.depth is not None:
        trace, onset, period = classify(args.depth)
        print(json.dumps({"depth": args.depth, "least_period": len(trace.cycle),
                          "least_onset": len(trace.prefix), "joint_period": period,
                          "joint_onset": onset}))
    elif not args.self_test:
        parser.error("supply a nonnegative depth or --self-test")
