# Earlier results included in the offline replay

Three prior OEIS statements have standalone proofs in this package. Each module preserves the source definitions and the mathematical proposition in the earlier statement, gives that proposition the name `Claim`, and proves it or its negation. The checker can load all three at once because each has its own namespace. The archival Rule 137 proof previously had a linter verdict and a separately checked recurrence witness. This replay typechecks the **entire proposition**, including its power-series conjunct, in the restored Mathlib environment. The compilation log records the theorem axioms. [Kernel transcript](../verification/iii/previous-results-kernel.txt)

| OEIS problem | Checked result and prior work |
| --- | --- |
| A389536 | Paul D. Hanna introduced the sequence and conjectured its mod-four law in 2025. For every $n>1$, the residue is two exactly at $n=2^k+1$, and is zero elsewhere. The recurrence comes from binomial expansion after writing $B=A/x$ in $xA(x)=A(x^2+2x^3)$. Trureturing had already published a formal proof. The copied Bropdrop proof is a separate derivation. [OEIS](https://oeis.org/A389536) · [Earlier Trureturing proof](https://www.trureturing.org/research/oeis-a389536-substitution-square-cube-mod-four/) · [Bropdrop statement PR](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/12928) · [Lean theorem](../lean/PriorA389536.lean) |
| A131935 | Shiva Samieinia introduced the sequence and proved the endpoint transitions in Theorem 4.1 of Paper B. Colin Barker proposed the order-four recurrence and rational generating function in 2018. The module proves both statements from the endpoint transitions. The reviewed statement formalization is by ecirak42, who also supplied a complete Lean proof on the statement PR before the separate local proof. [OEIS](https://oeis.org/A131935) · [Samieinia, Paper B](https://www2.math.su.se/reports/2007/6/2007-6.pdf) · [Statement PR](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/8243) · [Earlier proof by ecirak42](https://github.com/ecirak42/open-math-agents/blob/f7bd743a15c7caa6b8fcd756a91892bbc07e7648/proofs/oeis-a131935.lean) · [Lean theorem](../lean/PriorA131935.lean) |
| A267515 | Robert Price introduced the Rule 137 center-column sequence. Colin Barker proposed the recurrence and generating function in 2016. R. J. Mathar reported the counterexample at index 62 on April 12, 2019. The recurrence requires the bits at 55 and 62 to agree. Lean computes zero and one, respectively, and refutes the conjunction through its recurrence. The platform statement submitted by eliayousf merged in commit `247650ef53754bf5313a657cd5ef6ce523aa1037`. [OEIS](https://oeis.org/A267515) · [Statement PR](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/8448) · [Lean disproof](../lean/PriorA267515.lean) |

## A402459 remains open

Himesh Neupane’s 2026 base-three question asks whether incrementing every digit of a positive ternary square containing only zeroes and ones can give another square. The earlier investigation established restrictions on a possible counterexample. It left both the original question and the stronger lower-half digit conjecture open. The compiled modules cover the following claims. [OEIS A402459](https://oeis.org/A402459)

- A lower-half digit obstruction, **if proved**, would rule out the original square shift. Digitwise increment equals adding $(3^L-1)/2$. [Conditional reduction](../lean/PriorA402459Reduction.lean)
- A counterexample would require at least four ones in at least two runs. The source excludes the separate one-, two-, and three-one cases and the single-run case. [Sparse cases](../lean/PriorA402459SingleRun.lean)
- The local square-root classification gives exact valuations and residue multiplicities. For every length $L\ge3$ a suitable lower square admits coherent upper square roots at every finite 3-adic precision. This last statement concerns congruences and supplies no integral upper square. [Local classification](../lean/PriorA402459SingularCases.lean) · [All-length construction](../lean/PriorA402459AllLengths.lean)
- At every length $132t+66$ an explicit eligible pair has a two in the fourth ternary position from the right. This supplies one pair at each such length. [Factor family](../lean/PriorA402459Family.lean)

The source snapshot of the A402459 investigation is Git commit `91dad2cabebae7a2b5d96bebed00ae9cf91e49bb`. Only local module names in import declarations changed where needed to load the complete package. Every other byte of the eleven mathematical sources matches the snapshot. The Lean theorems keep their original namespaces.

## Source correspondence

The following SHA-256 digests identify the original standalone statement and proof inputs used for the three joined modules. The statement headers and sequence definitions come from the named platform statements. The proof scripts come from the previous Bropdrop workspace artifacts. Each previous input can be identified without credentials, drafts, or an active platform checkout. The current module hashes also appear in the package manifest.

| Module | Earlier statement SHA-256 | Earlier proof SHA-256 | Standalone module SHA-256 |
| --- | --- | --- | --- |
| `PriorA389536` | `c808971bfb3f6dcdfa4c260337c42234076d2dc8f38dd75f90623f9dc7202d43` | `9530c5ac3569b46786ff0c651c3f78bc13919314513e66fbfa83d4432d65db13` | `34b7cef0556ae0f657ae02fc18d10cd2e97e8dcc71eae39067864bc9d22d6772` |
| `PriorA131935` | `0004b7fe79dc384f3f8d9b0e36305af6b37adcd6e761c2681e7f2e9ad99bf30e` | `064285a77c3900c45860f09c8f2d0bee20915f222abd2dbd406db6ada72f8089` | `a4802a6c25205cc57d8faf0dce53624c6c4edd3865b315c3561c98d7a47de692` |
| `PriorA267515` | `bd5afc91c9f507836e472ed0bbdca6c62e7e56eaa411a08d770eb9f041a49d22` | `94f0906426424ed8370c249c0e9a1a229dfff278f812570b9ed516e1c015b1d5` | `031447ba754151a32ae06a0e486d59577f963f9795b248404913e86c43097a99` |

### Copied A402459 modules

| Path in earlier snapshot | Earlier SHA-256 | Standalone module | Copied module SHA-256 |
| --- | --- | --- | --- |
| `local/AllLengths.lean` | `13d63236670a788d249f069dc9fca1e75785232fca21b1740c2eb858620107fd` | [PriorA402459AllLengths](../lean/PriorA402459AllLengths.lean) | `407059e4af0e9675cd64d46dbd7875eb0f5261a2e3713c7267ebe80fb245a992` |
| `local/LocalObstruction.lean` | `a4771e9d011edad641e83b026e141717b5f7c483b6355a3f02a447726722ec82` | [PriorA402459LocalObstruction](../lean/PriorA402459LocalObstruction.lean) | `902c61af86e038a350ad21939ecc7c7c4b930ecdce2915c78c9ed8df7eaeda43` |
| `local/Reduction.lean` | `02c42ba65998e58284e0782bd1cbc0a8f637acc274efcb5df1b9642a3f17d416` | [PriorA402459Reduction](../lean/PriorA402459Reduction.lean) | `02c42ba65998e58284e0782bd1cbc0a8f637acc274efcb5df1b9642a3f17d416` |
| `local/ScaledBranches.lean` | `bec68ee2d7892df304a4d8acc07ad5402f53717b405c80d4b54787438f844918` | [PriorA402459ScaledBranches](../lean/PriorA402459ScaledBranches.lean) | `3bbc0e8f02177b544499c8c6c0942bc77f883e4d65c084f816ecb30d107dc90b` |
| `local/SingularCases.lean` | `b15f526f350624b28ad6e52b17bbdb0a676c847e94e2d94b0e46b55b9613a07e` | [PriorA402459SingularCases](../lean/PriorA402459SingularCases.lean) | `bc58acaaf7894c4ac1aa82a6996c929883232afd8f74ab57c5a71d33f879d312` |
| `local/UnitBranches.lean` | `69752c0ade1ab87239b5637236361ce8c915e5568da01ff9b64718f0b567796e` | [PriorA402459UnitBranches](../lean/PriorA402459UnitBranches.lean) | `a8250c9afee3364ebf9446ab294c3be801d036a65c6ecee2d89d55aa14532d44` |
| `local/UnitLifting.lean` | `1178a49f6303ef9fe4baa96005b54580c19285f7bba59ee45ad796beff0a0d51` | [PriorA402459UnitLifting](../lean/PriorA402459UnitLifting.lean) | `1178a49f6303ef9fe4baa96005b54580c19285f7bba59ee45ad796beff0a0d51` |
| `digits/TwoOnes.lean` | `a097601fa689c0c3599de5e3b3b32c0a67755838348c405ba7ffa2f0e78fad28` | [PriorA402459TwoOnes](../lean/PriorA402459TwoOnes.lean) | `a097601fa689c0c3599de5e3b3b32c0a67755838348c405ba7ffa2f0e78fad28` |
| `divisors/Family.lean` | `8ea59eb83be6191a8f87c45a20885d58875a065767bcf10d8c1ec493610c3af7` | [PriorA402459Family](../lean/PriorA402459Family.lean) | `8ea59eb83be6191a8f87c45a20885d58875a065767bcf10d8c1ec493610c3af7` |
| `sparse-lean/SingleRun.lean` | `4c6617d4ebb3f8b417cac1c525faab91f4b99f9d8b9f3eb8d99b4eb79a562603` | [PriorA402459SingleRun](../lean/PriorA402459SingleRun.lean) | `950ac47a97d9695a7e06acc051ddeedc385d1b2c98a1438e92412bcc527458a4` |
| `sparse-lean/SingleRunAux.lean` | `528c26373eab2d133c2328956840d6a6c643b14730ca21d69a0a3e77c7639112` | [PriorA402459SingleRunAux](../lean/PriorA402459SingleRunAux.lean) | `528c26373eab2d133c2328956840d6a6c643b14730ca21d69a0a3e77c7639112` |

### OEIS entries

The entries come from the OEIS data mirror at revision `091a90f51479669655f4e46343867ea2abd5d4ff`. [OEIS data snapshot](https://github.com/oeis/oeisdata/tree/091a90f51479669655f4e46343867ea2abd5d4ff)

| Entry | OEIS source SHA-256 |
| --- | --- |
| A389536 | `2eb52db235af8c6d06289417c465df1ee05ec1a53c56e2ce24bcba13a3d926fa` |
| A131935 | `929ac4b570953f147b817970d7716680f18779da7d25339c0841ec50473615bf` |
| A267515 | `da914e93e8c614cb0b7842fc99591f36c560c29464ebd562feed768b074971e6` |
| A402459 | `46c9a6833b9d59ac4df60df7ce361dfbfc4dcb323ecdb9483c8b3c04b82899e2` |
