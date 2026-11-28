"""Verify the SHA-256 ledgers from each research phase at their declared roots."""
import hashlib
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
BASE = ROOT / "studies/governed-discovery"
PRIOR = ROOT / "studies/discovery-iv"
CURRENT = ROOT / "studies/discovery-v"


def ledger_paths():
    for parent in (ROOT / "releases", ROOT / "reviews"):
        for path in sorted(parent.glob("*/*")):
            if path.name in {"ASSETS.sha256", "SHA256SUMS", "LIGHTWEIGHT.sha256"}:
                yield path, ROOT
    standalone = ROOT / "publications/a186997/formal-package"
    yield standalone / "SHA256SUMS", standalone
    yield standalone / "upstream-sources.sha256", BASE
    yield BASE / "governance/baseline-lean.sha256", BASE
    for name in ("arithmetic-review", "correspondence", "lean-baseline"):
        folder = PRIOR / "qualification" / name
        yield folder / "SHA256SUMS", folder
    yield PRIOR / "qualification/arithmetic-review/reviewed-inputs.sha256", PRIOR / "arithmetic"
    yield PRIOR / "qualification/lean-baseline/public-61-sources.sha256", BASE / "lean"
    yield CURRENT / "evidence/a368635/SHA256SUMS", CURRENT / "evidence/a368635"
    yield CURRENT / "catalog/sources/SHA256SUMS", CURRENT / "catalog"


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def check(manifest, base):
    records = 0
    for line in manifest.read_text().splitlines():
        match = re.fullmatch(r"([0-9a-f]{64}) [ *](.+)", line)
        if not match:
            raise ValueError(f"Unrecognized checksum line in {manifest}")
        expected, name = match.groups()
        target = (base / name).resolve()
        if not target.is_relative_to(base.resolve()) or not target.is_file():
            raise ValueError(f"Missing file or invalid path: {target}")
        actual = digest(target)
        if actual != expected:
            raise ValueError(f"{manifest.relative_to(ROOT)}: checksum mismatch at {name}: {actual}")
        records += 1
    if not records:
        raise ValueError(f"Empty manifest: {manifest}")
    return records


if __name__ == "__main__":
    total = 0
    for path, base in ledger_paths():
        count = check(path, base)
        print(f"PASS {count:4}  {path.relative_to(ROOT)}")
        total += count
    print(f"PASS {total} listed payload digests, including repeated historical attestations.")
