#!/usr/bin/env python3
"""Generate an exact finite instance of the finite-base repunit barrier."""
from fractions import Fraction
from math import isqrt
from pathlib import Path
import json


def divisors(n):
    low = []
    high = []
    for k in range(1, isqrt(n) + 1):
        if n % k == 0:
            low.append(k)
            if k * k != n:
                high.append(n // k)
    return low + high[::-1]


def main():
    blocks = []
    used = set()
    total = Fraction(0)
    for base in (2, 4, 8):
        period = 12
        repunit = (base ** period - 1) // (base - 1)
        ds = divisors(repunit)
        selected = ds[-period:]
        assert len(ds) >= 2 * period
        assert all(m * m >= repunit for m in selected)
        assert not used or min(selected) > max(used)
        rows = []
        for index, modulus in enumerate(selected):
            value = (base ** index - 1) // (base - 1)
            residue = value % modulus
            rows.append({"index": index, "modulus": str(modulus), "residue": str(residue)})
            assert modulus not in used
            used.add(modulus)
            total += Fraction(1, modulus)
        blocks.append({"base": base, "period": period, "repunit_at_period": str(repunit),
                       "divisor_count": len(ds), "classes": rows})
    assert total < Fraction(1, 10)
    assert all(2 % int(row["modulus"]) != int(row["residue"])
               for block in blocks for row in block["classes"])
    result = {"schema": "finite_even_base_repunit_barrier_v1", "bases": [2, 4, 8],
              "blocks": blocks, "density_upper_bound": str(total), "density_target": "1/10",
              "uncovered_integer": "2", "claim_scope": "all repunits in bases 2,4,8; not all integers"}
    output = Path(__file__).with_name("repunit_barrier_2_4_8.json")
    output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"output": str(output), "classes": len(used),
                      "density_upper_bound": str(total), "density_decimal": float(total),
                      "uncovered_integer": 2}, indent=2))


if __name__ == "__main__":
    main()
