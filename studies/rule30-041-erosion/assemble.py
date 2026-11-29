#!/usr/bin/env python3
"""Assemble the preserved growth lemmas and new erosion control, without edits."""
from pathlib import Path
import hashlib
import json

root = Path(__file__).resolve().parent
provenance = json.loads((root / "provenance.json").read_text())
pieces = [
    "import Ruliology.CellularAutomata.Rule30Prize\n",
    "import Ruliology.CellularAutomata.Rule30Realization\n\n",
    "/-! Finite-seed growth and erosion. Problem 1 remains open. -/\n\n",
]
for record in provenance["sources"]:
    data = (root / "sources" / record["file"]).read_bytes()
    assert hashlib.sha256(data).hexdigest() == record["sha256"]
    body = "".join(line for line in data.decode().splitlines(keepends=True)
                   if not line.startswith("import "))
    pieces.append("/- Source: " + record["file"] + "\n"
                  + record["origin"] + "\n"
                  + "SHA256: " + record["sha256"] + " -/\n")
    pieces.append(body + "\n")
target = root / "Rule30Submission.lean"
target.write_text("".join(pieces))
print(hashlib.sha256(target.read_bytes()).hexdigest(), target.name)
