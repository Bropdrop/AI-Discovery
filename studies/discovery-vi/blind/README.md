# Blind benchmark artifacts

The operator ran the frozen engine without access to the curator’s gold labels, then committed its predictions before unblinding. The two directories preserve their original manifests independently. The curator’s `private` subdirectory retains its pre-unblinding name to preserve the committed paths. Its contents are now part of the released evaluation.

* [Curator’s corpus design, primary-source gold, independent scores and proof limits](curator/README.md)
* [Operator’s locked evaluation protocol](operator/bench/PROTOCOL.md)
* [Raw assigned predictions](operator/heldout/assigned-predictions.json)
* [Operator’s post-unblinding score](operator/evaluation/score.json)
* [Independent curator’s case-by-case score](curator/results/scoring.json)
* [Canonical blind-generated compilation sources](generated)

The eleven files under `generated/` are exact copies of the operator’s generated Lean modules. The release driver compiles only this canonical set. The copy under `operator/assignment-proof/` remains available for the operator’s original hashes and reproduction scripts. Certificates address polynomial maps; their conclusions about source sequences depend on the source correspondence. [Worked false-positive example](../gates/README.md)
