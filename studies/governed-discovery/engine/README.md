# Screening OEIS generating functions

This Python tool searches definitions for a specific coefficient pattern. It tests whether a generating function reduces modulo a prime p to the solution of S=1+xSᵖ or to xS. In characteristic two, S has coefficient one exactly in degrees 0, 1, 3, 7, 15, …. The search selects equations by their mathematical form. It reads the offset and constant term to identify the candidate branch and uses no subsequent terms to score a match.

The pinned Left to Solve export contains 18,452 distinct OEIS rows. Its metadata reports 18,441. The run read all 18,452 corresponding primary OEIS records, obtained 805 distinct candidate equations across 349 records, and parsed an algebraic equation or recognized a scaled-inverse definition in 74 records. Tests at p=2, 3 and 5 returned five simple-root matches, one singular-branch match and four scaled-inverse matches. All six algebraic matches occurred at p=2. [Counts and input hashes](results/full/summary.json) · [Matched source equations](results/full/matches.jsonl)

| Machine result | OEIS entries | Interpretation |
|---|---|---|
| Simple root, target S | A168505, A186997, A368633, A368634 | The extracted equation and constant term determine S modulo two. |
| Simple root, target xS | A243760 | Its normalized branch has the shifted support 1, 2, 4, 8, …. |
| Singular root | A368635 | The target satisfies the quartic, and its derivative at the chosen constant term vanishes. The automatic test leaves branch selection open. |
| Scaled-inverse form | A393856, A393857, A393858, A393859 | The source equation matches A(x−xA(kx)/k)=x for k=4,5,6,7. This recognizer identifies the form; earlier work supplies proofs for the family. [Earlier family study](https://the-omega-institute.github.io/trureturing-mdbook/Blueprint/D5/S1/Recurrence/Invariants/ScaledReversionCongruence.html) |

**A186997 illustrates the boundary of the search.** The result establishes parity for Hanna’s defining series. Yildiz had already proved this parity pattern in 2011. Bala’s two 2016 conjectures specify the exact powers of two dividing the coefficients, including even coefficients. The independent Lean theorem `GovernedDiscovery.A186997.bala_resolution` proves both valuation formulas from the defining equation. The `catalog_claim` field in an engine match records the imported problem statement, which may ask for more than the screening result establishes. [OEIS entry](https://oeis.org/A186997) · [Yildiz, Theorem 2.5](https://arxiv.org/abs/1106.5187) · [Formal resolution](../lean/A186997Resolution.lean)

## Replay the included sample

The sample contains three public records and their catalog rows. It exercises a simple root, a singular branch and a scaled-inverse equation. From this directory, use Python 3 with its standard library.

```sh
python3 -m unittest -v test_discover
python3 replay_sample.py
```

The replay compares the complete generated result and summary against the included files byte for byte. Five tests check expression restrictions, unit denominators, Frobenius substitutions, ambiguous branches, and 150 independently evaluated finite series calculations. [Test transcript](results/verification.txt) · [Sample output](results/sample/matches.jsonl)

## Reproduce the full catalog scan

Use an empty scratch directory with about 450 MB of free space. The fetcher downloads a roughly 201 MiB source archive and the catalog, verifies both SHA-256 checksums, and extracts only the catalog’s sequence records. It requires public HTTPS access. The scan after extraction is offline.

```sh
python3 fetch_inputs.py /tmp/oeis-discovery-inputs
python3 discover.py \
  --catalog /tmp/oeis-discovery-inputs/catalog.json \
  --seq-root /tmp/oeis-discovery-inputs/seq \
  --oeis-revision 091a90f51479669655f4e46343867ea2abd5d4ff \
  --output-dir /tmp/oeis-discovery-results
diff -u results/full/summary.json /tmp/oeis-discovery-results/summary.json
diff -u results/full/matches.jsonl /tmp/oeis-discovery-results/matches.jsonl
```

The public inputs are OEIS revision `091a90f51479669655f4e46343867ea2abd5d4ff` and Left to Solve catalog revision `738f7fc3f583c63f8be17d069927ee9c1aa64363`. The run records a SHA-256 hash of the catalog and a separate digest over the ordered identifiers and their individual record hashes. For a custom dataset, omit the optional revision label or supply its actual revision. The calculated content hashes identify what was processed. [Pinned OEIS source](https://github.com/oeis/oeisdata/tree/091a90f51479669655f4e46343867ea2abd5d4ff) · [Pinned catalog](https://github.com/GuillaumeBAUD-coder/open-math-agents/blob/738f7fc3f583c63f8be17d069927ee9c1aa64363/data/extra2.json)

## What the test establishes

For a parsed equation P(x,A)=0, let s be zero or one according to the constant term. Replace A with xˢY, substitute x=(Y−1)/Yᵖ, and clear powers of Y. A zero numerator certifies that the target solves the equation. A nonzero derivative P_Y at the chosen constant term then determines each successive coefficient uniquely. A nonzero numerator gives a first failing coefficient through expansion about Y=1. Only invertible denominators at the chosen branch can pass. [Formal power-series criterion](../lean/ImplicitCriterionPowerSeries.lean)

The accepted grammar covers explicit polynomial and rational arithmetic in x and A and some simple dilations of the argument. It has bounded term counts and degrees. The scan omits negative-offset records, explicitly conjectural equations, and unsupported constructions such as general compositional inverses, infinite sums and implicit multiplication. The scaled-inverse recognizer handles its one specified form independently. A formula line may describe an auxiliary series, so attaching a result to the OEIS sequence requires source review. Entries outside the catalog and unparsed definitions remain untested.

The sample OEIS records are unmodified files credited to their original contributors, including Paul D. Hanna, and to the OEIS Foundation. Each file retains its attribution fields. The catalog subset and quoted source fields in the result files retain the OEIS data attribution and CC BY-SA 4.0 terms. [Sample A186997 source](https://github.com/oeis/oeisdata/blob/091a90f51479669655f4e46343867ea2abd5d4ff/seq/A186/A186997.seq) · [Sample A368635 source](https://github.com/oeis/oeisdata/blob/091a90f51479669655f4e46343867ea2abd5d4ff/seq/A368/A368635.seq) · [Sample A393856 source](https://github.com/oeis/oeisdata/blob/091a90f51479669655f4e46343867ea2abd5d4ff/seq/A393/A393856.seq) · [OEIS terms](https://oeis.org/wiki/The_OEIS_End-User_License_Agreement) · [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/)
