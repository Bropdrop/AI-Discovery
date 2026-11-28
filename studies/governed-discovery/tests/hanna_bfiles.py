"""Check all published coefficients against the source recurrences."""
from pathlib import Path

sources = Path(__file__).resolve().parents[1] / "sources"
for sequence, t in ((368633, 3), (368634, 2), (368635, 5)):
    lines = (sources / f"b{sequence}.txt").read_text().splitlines()
    terms = [tuple(map(int, line.split())) for line in lines
             if line.strip() and not line.lstrip().startswith("#")]
    assert [n for n, _ in terms] == list(range(601))
    coefficients = [1]
    for n in range(len(terms) - 1):
        square = sum(coefficients[i] * coefficients[n-i] for i in range(n + 1))
        coefficients.append((1 if n % 2 == 0 else t) * square)
    assert coefficients == [a for _, a in terms]
    print(f"A{sequence}: all {len(terms)} original integer coefficients match")
