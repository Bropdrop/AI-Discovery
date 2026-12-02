#!/usr/bin/env python3
"""Independent certificate checker: only integer recurrence, no factorization."""
from fractions import Fraction
from pathlib import Path
import hashlib
import json
import sys


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check(path):
    raw = path.read_bytes()
    data = json.loads(raw)
    require(data.get("schema") == "finite_even_base_repunit_barrier_v1", "wrong schema")
    require(data["bases"] == [2, 4, 8], "unexpected requested bases")
    require([b["base"] for b in data["blocks"]] == data["bases"], "base inventory mismatch")
    seen = set()
    density = Fraction(0)
    hole = int(data["uncovered_integer"])
    require(hole == 2, "unexpected hole")
    records = []
    for block in data["blocks"]:
        base = block["base"]
        period = block["period"]
        require(isinstance(base, int) and base >= 2 and base % 2 == 0, "base must be even")
        require(isinstance(period, int) and period == 12, "unexpected period")
        rows = block["classes"]
        require(len(rows) == period, "missing exponent class")
        require(sorted(row["index"] for row in rows) == list(range(period)), "bad exponent partition")
        whole = 0
        for _ in range(period):
            whole = base * whole + 1
        require(str(whole) == block["repunit_at_period"], "period repunit mismatch")
        for row in rows:
            index = row["index"]
            modulus = int(row["modulus"])
            residue = int(row["residue"])
            require(modulus > 1 and modulus % 2 == 1, "modulus must be odd and >1")
            require(modulus not in seen, "duplicate modulus")
            seen.add(modulus)
            require(0 <= residue < modulus, "noncanonical residue")
            require(modulus * modulus >= whole, "upper-half-divisor size condition failed")
            # Starting at zero, the affine recurrence visits the required residue
            # at this index and returns to zero at the end of the period.
            state = 0
            found = None
            for j in range(period):
                if j == index:
                    found = state
                state = (base * state + 1) % modulus
            require(found == residue, "assigned recurrence value mismatch")
            require(state == 0, "affine orbit does not return after the asserted period")
            require(hole % modulus != residue, "claimed hole is covered")
            density += Fraction(1, modulus)
        records.append({"base": base, "period": period, "classes": len(rows),
                        "all_exponents_covered_by_periodic_orbit": True})
    require(len(seen) == 36, "wrong family size")
    require(density == Fraction(data["density_upper_bound"]), "density arithmetic mismatch")
    require(Fraction(data["density_target"]) == Fraction(1, 10), "unexpected target")
    require(density < Fraction(1, 10), "density too large")
    return {"status": "PASS", "certificate_sha256": hashlib.sha256(raw).hexdigest(),
            "distinct_odd_moduli": len(seen), "blocks": records,
            "density_upper_bound": str(density), "density_decimal": float(density),
            "uncovered_integer": hole, "integer_arithmetic_only": True,
            "formalization": "ordinary proof plus exact certificate; not Lean"}


if __name__ == "__main__":
    target = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("repunit_barrier_2_4_8.json")
    outcome = check(target)
    print(json.dumps(outcome, indent=2))
