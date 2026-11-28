# RULE30-005 · What a minimum ancestor can tell us

David Boyd (Bropdrop), research direction. OpenAI Codex, mathematical investigation, Lean proofs and reproducibility. Partial research for independent review.

**Every interval with six black singleton center readings contains an age whose minimum ancestral cost is at least six.** Such ages occur arbitrarily late. The proof uses a finite graph of realizable windows. A rank construction for every budget would imply the prize theorem; the all-budget construction remains open. [Parameterized theorem, sharpness and mathematical obstruction](parameterized-cost.md)

For the single black cell under Rule 30, the least population of any finite seed giving its entire center history takes the values **1, 3, 3, 6, 4** at ages 0 through 4. At age 3 there are exactly two minimum seeds. At age 4 there is exactly one. The two age-3 minimizers evolve to rows of different populations, even though their center histories remain equal forever.

A second theorem concerns every nonempty finite seed. On every arithmetic progression of times, the times when the population is at most any fixed budget have **zero upper Banach density**. The estimate is uniform over the starting point of the counting interval. It even holds after discarding any fixed number of cells behind the moving right boundary.

Wolfram’s Problem 1 asks whether the official singleton center disagrees with each positive lag at some time beyond every transient. That theorem remains open in this work. The bound proved here detects a difference in a window moving with the spatial boundary. It does not locate a disagreement in the center column. No prize submission or receipt is associated with this study.

## Read and reproduce

- [Mathematical proofs, exact minimum seeds and counterexamples](manuscript.md)
- [Lean source with all declarations](Rule30Submission.lean)
- [Budget-five rank generator](rank_certificate.py) and [the ten-window obstruction at the preceding depth](evidence/rank.json)
- [Official checker headlines](headlines.txt)
- [Pinned sources, credits and scope of the priority search](sources.md)
- [Earlier baseline integrity and both preserved 706-declaration receipts](evidence/baseline.json)
- [Local verification transcript](evidence/replay-primary.log)
- [Independent implementation of the finite certificates](check_examples.py) and [observed values](evidence/examples.json)

Install the kit's pinned Lean 4.35.0 with elan, or put that official release's bin directory on PATH. Use Git, Python 3, Bash and GNU coreutils. The new module depends only on the kit's core-Lean subproject. The prior 706 declarations remain in the four earlier studies with their original manifests and transcripts.

```sh
git clone https://github.com/WolframInstitute/Rule30PrizeKit.git kit
git -C kit checkout --detach 5fb591588cfa869bfdc47946799b5ddd70a903d1
(cd studies/rule30-005 && sha256sum -c SHA256SUMS)
studies/rule30-005/replay.sh "$PWD/kit"
```

The replay compiles the source, runs the pinned upstream checker in partial mode, invokes the separate Lean kernel checker, audits the transitive axiom set of every local declaration and compares finite witnesses with a second implementation. The upstream checker itself emits a deprecation warning about its replay API. Its JSON verdict and explicit target list record exactly what passed. Replaying the earlier combined development separately requires its original dependencies and its unchanged replay script.
