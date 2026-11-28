"""Check statement witnesses, axis completeness, dataset accounting and inherited registries."""
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def read(path):
    return json.loads((ROOT / path).read_text())


def require(test, reason):
    if not test:
        raise ValueError(reason)


def main():
    book = read("registry/discovery-v.json")
    rows = book["entries"]
    require(len({row["id"] for row in rows}) == len(rows), "Duplicate claim ID")
    for row in rows:
        require(all(row.get(axis) for axis in book["axes"]), row["id"] + " lacks an axis")
        src = (ROOT / row["file"]).read_text()
        definition = r"\btheorem\s+" + re.escape(row["declaration"]) + r"\b"
        require(re.search(definition, src), row["id"] + " lacks its Lean witness")
    for question in book.get("open_questions", []):
        require(all(question.get(axis) for axis in book["axes"]), question["id"] + " lacks an axis")
        require((ROOT / question["evidence"]).is_file(), "Missing evidence for "+question["id"])
    require(all((ROOT/path).is_file() for path in book["inherited_registries"]), "Missing inherited ledger")
    catalog = ROOT / "studies/discovery-v/catalog"
    summary = json.loads((catalog/"results/summary.json").read_text())
    rows_grid = json.loads((catalog/"results/ledger.json").read_text())
    models = [model for entry in rows_grid for form in entry["forms"] for model in form["models"]]
    require(sum(m[-1] is None for m in models)==summary["comparison_counts"]["identical"],
            "Equality count disagrees with the ledger")
    require(sum(m[-1] is not None for m in models)==summary["comparison_counts"]["refuted"],
            "First-disagreement count disagrees with the ledger")
    require(summary["catalog_records"]==summary["records_with_normalized_map"]+
            summary["records_without_normalized_map"], "Screening counts disagree")
    print(f"PASS {len(rows)} qualified research entries, all six axes and declaration witnesses.")
    print(f"PASS {len(models)} normalized-map comparisons, all counts derived from the published ledger.")


if __name__ == "__main__":
    main()
