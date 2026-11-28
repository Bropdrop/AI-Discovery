"""Verify the immutable 24 original Lean modules against the baseline manifest."""
import hashlib
from pathlib import Path

root = Path(__file__).resolve().parents[1]
manifest = root / "governance" / "baseline-lean.sha256"
expected = "3decda95ac785054dc59976d29fbb077deb1e7495e35f3188736e8e021d28469"
if hashlib.sha256(manifest.read_bytes()).hexdigest() != expected:
    raise SystemExit("Baseline module manifest digest differs from the recorded digest")
rows = manifest.read_text().splitlines()
if len(rows) != 24:
    raise SystemExit("Expected 24 original modules")
for row in rows:
    digest, relative = row.split("  ", 1)
    actual = hashlib.sha256((root / relative).read_bytes()).hexdigest()
    if actual != digest:
        raise SystemExit("Changed original source: " + relative)
print("All 24 original Lean modules matched commit 7d38016393726944be1b64dd9f435305437c3540.")
