#!/usr/bin/env python3
"""Independently audit the exact graph ranks and responses in MixedClock.lean.

This is a computational cross-check, not a substitute for Lean kernel replay.
The C++ validator constructs every transition cell by cell and uses backward
reachability to retain complete paths with equal endpoint rank. It uses neither
SCC construction nor the generator's forward/drop envelope certificates.
"""
from hashlib import sha256
from pathlib import Path
import argparse
import json
import re
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path,
                        default=Path(__file__).with_name("MixedClock.lean"))
    args = parser.parse_args()
    data = args.source.read_bytes()
    source = data.decode()
    expected = (
        "def A : List Bool := true :: List.replicate 10 false",
        "def B : List Bool := List.replicate 3 true ++ List.replicate 17 false",
        "def macroWord : Nat → List Bool\n  | 0 => A ++ A\n  | 1 => A ++ B\n  | 2 => B\n  | _ => []",
        "def rank (s : Nat) : Nat := (rankData >>> (4*s)) % 16",
        "def response (a r i : Nat) : Bool := (macroWord a).getD i false || (ones a r).testBit i",
    )
    for declaration in expected:
        if source.count(declaration) != 1:
            raise ValueError("Unexpected data interface: " + declaration)
    packed_matches = re.findall(r"^def rankData : Nat := 0x([0-9a-f]+)$", source, re.M)
    if len(packed_matches) != 1:
        raise ValueError("Expected one packed rank declaration")
    packed = int(packed_matches[0], 16)
    if packed.bit_length() > 4 * 16384:
        raise ValueError("Packed rank data exceeds the declared state space")
    ranks = [(packed >> (4 * s)) & 15 for s in range(16384)]
    if max(ranks) >= 14:
        raise ValueError("A state has an out-of-range rank")
    ones_block = source.split("def ones : Nat → Nat → Nat\n", 1)[1].split("def response", 1)[0]
    masks = {}
    for a, numbers in re.findall(r"^  \| ([012]), r => \(\[([0-9, ]+)\] : List Nat\)\.getD r 0$", ones_block, re.M):
        values = [int(x.strip()) for x in numbers.split(",")]
        if len(values) != 14 or int(a) in masks:
            raise ValueError("Unexpected response table")
        masks[int(a)] = values
    if set(masks) != {0, 1, 2}:
        raise ValueError("Incomplete response table")
    A, B = "1" + "0" * 10, "111" + "0" * 17
    words = [A + A, A + B, B]
    certificate = "14 3 14\n" + "\n".join(words) + "\n"
    certificate += " ".join(map(str, ranks)) + "\n"
    certificate += "\n".join(" ".join(str(masks[a][r]) for a in range(3))
                             for r in range(14)) + "\n"
    cpp = Path(__file__).with_suffix(".cpp")
    with tempfile.TemporaryDirectory(prefix="rule30-independent-audit-") as directory:
        work = Path(directory)
        binary = work / "audit"
        fixture = work / "certificate.txt"
        fixture.write_text(certificate)
        subprocess.run(["c++", "-O2", "-std=c++17", str(cpp), "-o", str(binary)],
                       check=True, capture_output=True, text=True)
        result = subprocess.run([str(binary), str(fixture)],
                                check=True, capture_output=True, text=True)
    print(json.dumps({
        "source_sha256": sha256(data).hexdigest(),
        "validator_sha256": sha256(cpp.read_bytes()).hexdigest(),
        "export_sha256": sha256(certificate.encode()).hexdigest(),
        "result": result.stdout.strip(),
        "formal_status": "computational_cross_check_only",
    }, indent=2))


if __name__ == "__main__":
    main()
