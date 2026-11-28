"""Independent finite-cone check. Standalone Python; the universal proofs are in Lean."""
import itertools
import json


def step(row):
    if not row:
        return set()
    return {
        i for i in range(min(row) - 1, max(row) + 2)
        if (i - 1 in row) ^ ((i in row) or (i + 1 in row))
    }


def readings(row, ticks):
    result = []
    for _ in range(ticks):
        result.append(int(0 in row))
        row = step(row)
    return result


def survivor_counts(row, budget, horizon):
    target = readings(row, horizon + 1)
    counts = []
    for tick in range(horizon + 1):
        sites = range(-tick, tick + 1)
        count = sum(
            readings(set(seed), tick + 1) == target[:tick + 1]
            for k in range(min(len(sites), budget) + 1)
            for seed in itertools.combinations(sites, k)
        )
        counts.append(count)
    assert counts[-1] == 0
    return {"seed": sorted(row), "excluded_budget": budget, "prefix": target, "survivors": counts}


if __name__ == "__main__":
    actual = [{0}]
    for _ in range(4):
        actual.append(step(actual[-1]))
    four = {-3, -2, -1, 0}
    certificates = {
        "singleton_age_1": survivor_counts(actual[1], 2, 2),
        "singleton_age_3": survivor_counts(actual[3], 5, 9),
        "singleton_age_4": survivor_counts(actual[4], 3, 7),
        "four_consecutive": survivor_counts(four, 3, 5),
        "four_consecutive_shift": survivor_counts(step(four), 2, 4),
    }
    # Each retained parent already meets all earlier readings.
    classes = {}
    for age, budget, horizon in [(2, 3, 8), (3, 6, 12), (4, 4, 8)]:
        target = readings(actual[age], horizon + 1)
        candidates = {()}
        counts = []
        for t, bit in enumerate(target):
            extensions = [(), (0,)] if t == 0 else [(), (-t,), (t,), (-t, t)]
            candidates = {
                tuple(sorted(s + e))
                for s in candidates for e in extensions
                if len(s) + len(e) <= budget and readings(set(s + e), t + 1)[-1] == bit
            }
            counts.append(len(candidates))
        classes[str(age)] = {"budget": budget, "prefix": target, "survivors": counts,
                             "seeds": sorted(candidates)}
    print(json.dumps({"lower_bounds": certificates, "minimum_seeds": classes}, indent=2,
                     sort_keys=True))
