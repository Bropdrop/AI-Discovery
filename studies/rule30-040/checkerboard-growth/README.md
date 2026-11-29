# Where western checkerboard patches come from

The centered singleton has a 12-cell checkerboard ending at site $-2$ at age 5144. Its last four steps have exact widths $2,5,8,11,12$. We found a construction that works for every requested number of steps $H$ when the initial finite seed can depend on $H$. The singleton obeys an additional right-edge constraint that excludes this construction at that boundary. Arbitrarily large patches at the fixed site $-2$ of the singleton remain unproved. [Earlier patch-to-center theorem](../western-checkerboard/README.md) · [Lean construction](Reservoir.lean) · [Singleton exclusion](Wall.lean)

## An exact one-tick rule

Let $w$ count consecutive alternating cells read west from a black endpoint $r$, including $r$. Given at least four matched cells in the new row, read the old row at $r$ and $r+1$. The following three alternatives are exhaustive. Gate words in this table are spatial, read west to east in the old row.

| Old bits at $r,r+1$ | Required old word | Old endpoint | Change in width |
|---|---|---|---|
| $1,*$ | Old endpoint black | $r$ | $-1$ |
| $0,0$ | `100` at $r-1$ through $r+1$ | $r-2$ | $+1$ |
| $0,1$ | `10001` at $r-3$ through $r+1$ | $r-4$ | $+3$ |

For the proof, apply Rule 30 to the six old inputs that produce the four outputs `0101`. The only possible inputs, west to east, are `101010`, `101011`, `101100` and `110001`. Each has the same black input at $r-4$. From this point, the remaining test moves west one site through the inverse rule. When adjacent known inputs alternate, their OR is one, so the next required input is uniquely determined. This proves both directions at every width and transports the first western mismatch. The hold formula applies even to a single black cell. [Proof of the three cases](Growth.lean)

A `100` gain blocks another immediate gain. Immediately east of the new endpoint, the next pair is $(z,z\lor h)$ for two exterior input bits $z,h$. Both gain types require `10` there. Consequently every small gain except possibly the final one has to pay for a hold. If $N$ counts the `10001` gains along the particular backwards history ending at a western singleton patch, then

$$
w \le 4+3N.
$$

The machine-checked estimate improves four to three when the two eastern bits are ready for another gain. The backwards count stops when fewer than four cells match. At age zero the singleton is white at every candidate western endpoint. In the proof, a blocked endpoint contributes one unit to the estimate. A hold can spend that unit, a small gain creates it, and only a four-site gain can add three more. Rule 150 sends the inner sites of `0011` to `10`, while Rule 30 sends them to `11`. [Counting proof](Growth.lean) · [Rule 150 control](Example.lean)

## What happened at age 5144

| Age | Black endpoint | Exact width | Word used on the next tick |
|---:|---:|---:|---|
| 5140 | $-16$ | 2 | `10001` |
| 5141 | $-12$ | 5 | `10001` |
| 5142 | $-8$ | 8 | `10001` |
| 5143 | $-4$ | 11 | `100` |
| 5144 | $-2$ | 12 | |

Lean checks every width, its first mismatch and every listed gate against the kit's proven packed singleton evolution. In all three moves of the one-tick rule the western endpoint advances one site per tick. This particular western endpoint is at $t-5157$. At age 5159 its first two sites, 2 and 3, are both black. That continuation has lost its checkerboard. More generally, for a western endpoint $t-j$ with fixed $j\ge2$, the sites $t-j,t-j+1$ are both white at every multiple of $2^j$. This follows from the official right-diagonal clocks and the singleton initial row. It interrupts every continuously carried patch on that ray, even if its eastern endpoint moves. [Observed history](Example.lean) · [General interruption theorem](Ray.lean)

## A scalable finite-seed construction

For every $H\ge1$ let $r=-2-4H$. A seed supported on $[r,-H]$, black at each endpoint, has an exact checkerboard of width $2+3k$ ending at $r+4k$ for every $0\le k\le H$. In particular its final checkerboard has width $2+3H$ and ends at the fixed site $-2$. The seed changes with $H$. [Construction and induction](Reservoir.lean)

The construction reads bits from the rightmost black cell toward the west. In these moving coordinates a step sends a prior bit $x_j$ to $y_j=x_j\oplus(x_{j-1}\lor x_{j-2})$. Therefore an output word has a unique predecessor prefix once the two eastern input bits are fixed. Begin with `10001`. At each stage invert the entire prefix with two white exterior bits, then append `001` at its western end. This increases its length by three.

After two stages the prefix ends in `0011110001`. At each subsequent stage its final ten bits belong to the following closed set.

| Current suffix | Possible next suffixes |
|---|---|
| `0011110001` | `0011110001`, `0101110001` |
| `0101110001` | `0011110001` |

The two-state check covers all four incoming inverse bit pairs. Both suffixes end in `10001`, as do the first two prefixes. Thus one more gain is available at every stage. After $H-1$ inversions the prepared prefix has length $3H+2$. Place it directly east of the two-cell starting patch. The forward rule consumes one prepared prefix per tick. This gives the theorem by induction on $H$, independently of any finite numerical agreement.

For $H=8$ the explicit initial bit mask is `0x74a19e3`, with its low bit at site $-34$. It reaches an exact width of 26 at site $-2$ on tick eight. The reference implementation generates the seed from $H$ and checks each step with the forward rule. [Generator](check.py) · [Reproduced readings](evidence/reference.log)

## Where the construction stops helping the singleton

At the end of this construction the black endpoint lies two cells behind the rightmost occupied site. For the true singleton, the six bits at depths 0 through 5 from its right edge repeat every eight ticks. Encoded with depth zero in the low bit, the successive words are $1,7,25,47,17,55,9,63$. The nonlinear diagonal update carries the last word back to the first. At no phase do depths 2 through 5 read `1010`. Hence for **every** age $t$, four alternating cells with a black endpoint at the moving site $t-2$ are impossible. This leaves the interior site $-2$ available, as the age-5144 example shows. [All-age singleton proof](Wall.lean)

It is also possible to put the prepared word inside a larger row. Agreement on the $5H+3$ cells from $-4H-4$ through $H-2$ suffices by the radius-one light cone. This interval already contains a white block from $1-H$ through $H-2$. For $H\ge2$ it forces $H-1$ white center readings starting at launch. An attempt to establish this full word in singleton rows for unbounded $H$ would have to prove those unbounded white runs as well. [Finite-word theorem](Transplant.lean)

The remaining obligation is to force unbounded net growth along histories ending at the **fixed western site** in the genuine singleton. Tracing back to width at most three, the net change is three for each four-site gain, one for each two-site gain, and minus one for each hold. The one-tick exclusion controls the two-site gains. The present argument gives no lower bound on how much four-site gain survives the holds at that site.

## Reproduction and attribution

From this directory, run the script against either recorded revision of Wolfram's kit using its pinned Lean 4.35.0 environment.

```sh
python3 check.py --gains 8
./replay.sh /path/to/Rule30PrizeKit
sha256sum -c SHA256SUMS
```

Each run assembles the local sources, invokes the official partial-claim checker, replays the module through the standalone kernel checker and audits all transitive axioms. The two runs used separate official checkouts on the same host. The exact prize theorem remains open. [Verifier replay](evidence/official-5fb5915.log) · [Second replay](evidence/official-c8d7315.log)

David Boyd (Bropdrop) directed the singleton investigation. OpenAI Codex developed the ancestry classification, the finite-seed construction and these proofs. The official kit supplied Rule 30 evolution, the packed singleton row theorem and the periodic right diagonals. The generic backwards erosion of a checkerboard and the earlier forward propagation estimate are prior ingredients. [Official erosion theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5fb591588cfa869bfdc47946799b5ddd70a903d1/lean/Ruliology/CellularAutomata/Rule30BlackRunErosion.lean) · [Official right diagonals](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5fb591588cfa869bfdc47946799b5ddd70a903d1/lean/Ruliology/CellularAutomata/Rule30Diagonals.lean)
