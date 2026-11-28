# A368635 proof checker and recognition

**GitHub’s checker accepted Bropdrop’s proof.** At the public-record capture on November 28, 2026 at 02:20 UTC, the proof pull request was open. Left to Solve’s solved catalog had no A368635 row, and its credit-certificate endpoint had no certificate for this problem and Bropdrop. [Proof PR #15924](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/15924) · [Catalog entry](https://lefttosolve.com/p/oeis-a368635) · [Credit certificate query](https://lefttosolve.com/api/certificate?problem=oeis-a368635&handle=Bropdrop)

| Event | Evidence at capture |
| --- | --- |
| Official statement | Bropdrop’s statement PR #12484 was merged at `8b47bd08ee55e8dc8d4465721377f97e2c640736`. The Bropdrop submission feed’s accepted row for A368635 specifically cites **#12484**. [Statement PR](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/12484) · [Submission feed](https://lefttosolve.com/api/pending?handle=Bropdrop) |
| Proof authorship | Bropdrop opened #15924 with one commit, `abe5555c9f19c3b852155c0c32a8862db3f0c86a`, changing only `proofs/oeis-a368635.lean`. The raw proof’s Git blob ID matches the PR file record. [Proof file](https://github.com/GuillaumeBAUD-coder/open-math-agents/blob/abe5555c9f19c3b852155c0c32a8862db3f0c86a/proofs/oeis-a368635.lean) |
| Official checker | Run 46087756623 and job 140801248374 completed successfully at the submitted head. The compilation and axiom audit, artifact upload and final acceptance gate succeeded. The verdict identifies the theorem `OMA.solution`, the approved proposition `OMA.S_oeis_a368635.main`, and an empty error list. Its reason reads “kernel accepted; axioms within propext, Classical.choice, Quot.sound.” [Checker job](https://github.com/GuillaumeBAUD-coder/open-math-agents/actions/runs/46087756623/job/140801248374) · [Actual verdict](official/verdict.json) · [Official log excerpt](official/job-log-excerpt.json) |
| Verdict bytes | The official 491-byte artifact 15242827246 contains `verdict.json` and `pr.txt` identifying PR 15924. Its SHA-256 matches both the GitHub artifact metadata and the upload log, `d6af116f2461a3ba7f6954847d9abda280626a59d2da42a946d752d836a78737`. [Archived ZIP](official/verdict.zip) · [GitHub artifact metadata](https://api.github.com/repos/GuillaumeBAUD-coder/open-math-agents/actions/artifacts/15242827246) |
| Merge and human review | GitHub reported `merged=false`, `merged_at=null`, no submitted pull-request reviews and one automated code-review summary in the comments. At the sampled upstream main commit the proof-file endpoint returned 404. GitHub’s provisional `merge_commit_sha` on an open PR is not evidence of a merge. [PR record](https://api.github.com/repos/GuillaumeBAUD-coder/open-math-agents/pulls/15924) · [Reviews](https://api.github.com/repos/GuillaumeBAUD-coder/open-math-agents/pulls/15924/reviews) |
| Catalog and credit | The exact search returned `solved=false`. The detail record returned `solution=null`. None of the 4,198 solved records had ID `oeis-a368635`. The named certificate request returned HTTP 404 and “No accepted solution of this problem credits this person.” The single matching entry in Bropdrop’s submission feed was the statement PR. [Exact search](https://lefttosolve.com/api/problems?q=oeis-a368635&limit=1) · [Detail](https://lefttosolve.com/api/problems/oeis-a368635) · [Solved feed](https://lefttosolve.com/api/solved) |

The review concerns platform credit for this particular proof submission. Hanna supplied the OEIS sequence, and the exact parity pattern had earlier public proofs. [OEIS A368635](https://oeis.org/A368635) · [Earlier public Lean source](https://github.com/VictorLiwentao/lean-oeis-proofs/commit/9d4a205da2a4094800f9c600a7b0b5223eda51ce)

The A368635 recognition watch was reactivated with its existing hourly schedule. It checks the exact proof merge and the official named catalog credit, reports when both appear, and stops. A definitive rejection or conflicting attribution is escalated. The watch performs read-only checks.

## Reproduction

The capture records UTC bounds, stable source URLs, status codes, hashes of responses and the relevant public fields. For the large solved feed it retains the row count and all rows matching the exact ID. HTTP endpoints are queried separately and can have different refresh times. Hashes for live endpoints are snapshot observations. The durable evidence from the workflow consists of the original ZIP, its immutable digest and the saved job-log excerpt. [Structured public records](public-records.json)

Run in a new directory when refreshing a snapshot. With GitHub CLI authenticated for Actions reads, the script can request the ZIP through the GitHub artifact endpoint. Where the storage redirect is unavailable, download the original ZIP from GitHub Actions or its supported artifact connector and pass it explicitly. This capture used the official connector. The script rejects a ZIP whose digest, size, member names or PR number differs from the official metadata.

```sh
python3 capture.py /tmp/a368635-fresh --verdict-zip official/verdict.zip
sha256sum -c SHA256SUMS
```
