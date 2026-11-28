"""Replay the three included OEIS records and compare the complete generated output."""
from pathlib import Path
import tempfile
from discover import discover

ROOT = Path(__file__).resolve().parent
REVISION = "091a90f51479669655f4e46343867ea2abd5d4ff"


def main():
    with tempfile.TemporaryDirectory() as workdir:
        output = Path(workdir)
        discover(ROOT / "sample/catalog.json", ROOT / "sample/seq", output, [2,3,5], REVISION)
        for filename in ("matches.jsonl","summary.json"):
            expected = ROOT / "results/sample" / filename
            if (output / filename).read_bytes() != expected.read_bytes():
                raise SystemExit(f"Replay differed from {expected.name}")
        print("Sample replay matched both expected files byte for byte.")
        print("A186997: simple root modulo two")
        print("A368635: singular branch requiring review")
        print("A393856: scaled-inverse equation recognized")


if __name__ == "__main__":
    main()
