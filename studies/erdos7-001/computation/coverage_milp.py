"""Find an explicit large union for all distinct nontrivial divisors of L.

The MILP's floating-point upper bound is diagnostic ONLY. The output witness
is checked independently by exact residue enumeration and gives a rigorous
lower bound for maximum achievable coverage. Run with --seconds <= 50.
"""
import argparse
import json
from math import gcd, prod
from time import perf_counter

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import coo_array

from fiber_caps import divisors, factor, finite_fiber_bound


def solve(period, seconds):
    start = perf_counter()
    primes = list(factor(period))
    rad = prod(primes)
    surviving = [n for n in range(period) if gcd(n, rad) == 1]
    ds = [d for d in divisors(period) if d > 1 and d not in primes]
    options = [(d, a) for d in ds for a in range(d) if gcd(a, prod(factor(d))) == 1]
    index = {x: i for i, x in enumerate(options)}
    nx = len(options)
    ny = len(surviving)
    rows, cols, vals = [], [], []
    for j, n in enumerate(surviving):
        rows.append(j); cols.append(nx + j); vals.append(1)
        for d in ds:
            rows.append(j); cols.append(index[d, n % d]); vals.append(-1)
    for j, d in enumerate(ds):
        for a in range(d):
            if (d,a) in index:
                rows.append(ny + j); cols.append(index[d,a]); vals.append(1)
    mat = coo_array((np.array(vals, dtype=float),
                     (np.array(rows, dtype=np.int32), np.array(cols, dtype=np.int32))),
                    shape=(ny + len(ds), nx + ny)).tocsc()
    lower = np.zeros(nx + ny)
    upper = np.ones(nx + ny)
    # CRT multiplication by a unit normalizes the class modulo 9 to 1.
    if 9 in ds:
        for d,a in options:
            if d == 9:
                lower[index[d,a]] = upper[index[d,a]] = int(a == 1)
    constraints = LinearConstraint(mat,
        np.concatenate([np.full(ny, -np.inf), np.ones(len(ds))]),
        np.concatenate([np.zeros(ny), np.ones(len(ds))]))
    res = milp(np.concatenate([np.zeros(nx), -np.ones(ny)]),
               integrality=np.concatenate([np.ones(nx), np.zeros(ny)]),
               bounds=Bounds(lower, upper), constraints=constraints,
               options={"time_limit": seconds, "mip_rel_gap": 0.0})
    report = {"period": period, "elapsed_seconds": perf_counter()-start,
              "solver_status": int(res.status), "solver_message": res.message,
              "solver_upper_bound_is_not_a_proof": True,
              "baseline_certified_upper_bound": finite_fiber_bound(period)["coverage_upper_bound"]}
    if res.x is not None:
        chosen = [(p,0) for p in primes]
        chosen += [(d,a) for (d,a), x in zip(options, res.x[:nx]) if x > 0.5]
        assert len(chosen) == len(divisors(period))-1
        assert sorted(d for d,a in chosen) == divisors(period)[1:]
        covered = [n for n in range(period) if any(n % d == a for d,a in chosen)]
        report.update({"verified_witness_coverage": len(covered),
                       "uncovered_count": period-len(covered),
                       "witness": [{"modulus":d,"residue":a} for d,a in sorted(chosen)],
                       "diagnostic_mip_gap": float(res.mip_gap),
                       "diagnostic_total_coverage_upper_bound":
                           period-ny-float(res.mip_dual_bound)})
    return report


if __name__ == "__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--period", type=int, default=945)
    parser.add_argument("--seconds", type=float, default=45)
    args=parser.parse_args()
    assert 0 < args.seconds <= 50
    print(json.dumps(solve(args.period,args.seconds),indent=2))
