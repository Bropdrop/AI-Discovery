# Blind evaluation of the frozen polynomial-map engine

The released scanner made a mathematical claim on 18 of 23 preassigned comparisons. Of the 19 comparisons with known truth, it gave 14 correct answers, two incorrect equality claims and three abstentions. Of four comparisons equivalent to open problems, it abstained on two and emitted conditional equalities on two. The original records matter here. An accepted polynomial can produce a correct formal certificate even when an alternate equation fails to describe the target sequence.

The input set contained 19 constructed cases and four masked native OEIS records. Each opaque ID is a benchmark identifier. The native source records were A002295, A002296, A001006 and A001003. The curator fixed the gold labels and assigned target for each ID independently, and released only inputs to the engine operator. The operator committed the full output and the preassigned-target projection before the curator disclosed the gold. The engine received no gold labels, repair prompts or external inference calls. The freeze protocol records the release commit, grammar, model grid, resource limits and aggregation rule. [Protocol](bench/PROTOCOL.md) · [Predeclared scoring plan](evaluation/scoring-plan.md) · [Case records](evaluation/case-verdicts.json)

| Source truth | Raw equality | Raw disequality with correct first witness | Abstention |
|---|---:|---:|---:|
| True, 8 | 7 | 0 | 1 |
| False, 11 | 2 | 7 | 2 |
| Open, 4 | 2 | 0 | 2 |

The seven correct counterexamples include first differences at degrees 31, 44 and 57. All seven have the correct nonzero source-minus-target residue. One true input used unsupported notation. A false input whose first difference occurs at degree 65 exceeded the frozen polynomial-degree limit. The scanner also abstained on one of the four native records. The benchmark tests a deliberately mixed finite corpus, so these rates do not estimate precision across OEIS.

Two false equalities trace to alternate source fields that agree with all displayed terms. One introduced an explicit conjecture while disagreeing from degree 51. The other stated an unqualified but false formula and disagreed from degree 73. Retaining the frozen labels on conjectural formulas makes three calls conditional, including the two open cases. It still leaves the single false equality from an unqualified alternate field. Conservatively requiring a name-field equation yields 11 decisive correct answers, seven conditional calls and five abstentions. The frozen scanner produced source provenance, and made no bibliographic attribution predictions. [Three scoring tables](evaluation/score.json)

Lean generated 18 theorem declarations for the normalized equations used in the decisive cases. All compiled, the source scan covered 19 modules, the transitive axiom allowlist passed on 127 theorem declarations, and leanchecker replayed all 19 modules. There are zero newly formalized source-to-equation bridges for these held-out cases. In particular, transferring the normalized certificates for the misleading alternate formulas to the named series requires the unproved identification with those formulas. The remaining 1,633 grid comparisons have no independent gold labels. [Normalized certificates](assignment-proof/generated) · [Formal replay](heldout/assigned-proof-check.txt)

## Runtime

The 23-record scan ran three times on one logical CPU with identical raw output. Observed wall times were 0.5750, 0.5413 and 0.5770 seconds. The median was 0.5750 seconds, or 25.0 ms per source record. All three runs peaked at 12,160 KiB RSS. These times include interpreter startup and record loading, and exclude hashing, score calculation and proof verification. The separate fresh proof run took 175.5 seconds including compilation of its eight prior theory modules, generated files, transitive axiom audit and independent replay. The scanner had a 512 MiB address-space cap, a 120-second CPU budget and a 180-second wall deadline. [Resource measurements](heldout/resources.json)

## Reproduction

The engine source is byte-identical to the two scanner files in the pinned Discovery V release. Python 3.10 or newer and Linux are required for the resource harness. Run these commands from this directory. The runner requires a fresh output path.

~~~sh
sha256sum -c manifests/protocol.sha256
sha256sum -c manifests/engine.sha256
(cd inputs && sha256sum -c INPUTS.sha256)
python3 -B -m unittest discover -s bench -p 'test_*.py' -v
python3 -B bench/run_blind.py inputs/catalog.json inputs/seq /tmp/discovery6-fresh
python3 -B bench/project_targets.py /tmp/discovery6-fresh/predictions.json manifests/assigned-targets.json /tmp/discovery6-fresh/assigned.json
cmp /tmp/discovery6-fresh/predictions.json heldout/predictions.json
cmp /tmp/discovery6-fresh/assigned.json heldout/assigned-predictions.json
python3 -B bench/score.py
~~~

The file manifests/assigned-targets.json renames only the input field names d and m to arity and modulus. The generated proofs use the unmodified release generators on every preassigned decisive normalized map. The source checker verifies the pinned release and dependency revisions. Set up the public baseline using Lean 4.33.1 and the pinned formal-conjectures project with its Mathlib cache. [Discovery V sources and dependency pins](https://github.com/Bropdrop/AI-Discovery/tree/bc130307d944c80306610a472ac077fd9729fcea/studies/discovery-v/catalog)

~~~sh
python3 -B bench/verify_targets.py \
  --ledger heldout/run-1/ledger.json --predictions heldout/assigned-predictions.json \
  --out /tmp/discovery6-assigned-proofs --release /path/to/AI-Discovery-v3 \
  --project /path/to/formal-conjectures
~~~

| Commitment | SHA-256 |
|---|---|
| Runner and preregistered protocol manifest | 45f5c82782d78d41e74e433d3e17b4cce4c4bb63db9f9428cf09485812b7c5d6 |
| Curator’s public input checksum manifest | e66891001de643ef5ae2181cce086141c04c29ce3eea8e4180eaafe8e9743e0b |
| Curator’s gold before predictions | 430fa11165d8d7ac0d1600d56cadc55405789164abcf8518636feb2deca53ccb |
| Whole 1,656-decision prediction grid | 65b34e12867bb174bd5b5ee97bc1d075a881910bc5d59e1707dc43a08202b2fc |
| Preassigned 23 predictions before unblinding | d6aab879c7d4372728fb45a17f98103f333aaf32a8d83986246ddca4667b9bf4 |
| Raw scanner ledger | 16daddef62b17b6c61f3288531b99e99355220a817f82081ee57a5f00532e6ed |

The curator announced the input and gold commitments at 03:07:04 UTC on November 28, 2026. The bounded scan began at 03:07:26 UTC. The predictions were reported to the curator before the answer key was released. The content hashes support exact reproduction. The communication sequence supplies the evidence for blinding.

## Subsequent mathematical result

After the prediction freeze, a separate investigation of Hanna’s reflected series identified the exact best modulus for a first-order Catalan and central-binomial correction. The four literal OEIS cases give optimal moduli 36, 16, 100 and 9. This result has its own proof, prior-art note, formal verification and finite checks. [Mathematical result](research/RESULT.md)
