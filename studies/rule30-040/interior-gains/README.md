# What determines an interior checkerboard gain?

A Rule 30 row containing `10001` can extend a checkerboard by three cells in one tick. We proved an exact backward test for consecutive gains ending at site $-2$, and found two visits of the genuine singleton where the same terminal word gives different outcomes. Unbounded checkerboard width at this site remains open. It would force arbitrarily long black runs at the center, where the singleton also has arbitrarily late white readings. [Earlier patch-to-prize implication](../western-checkerboard/Patch.lean) · [One-tick gain theorem](../checkerboard-growth/Growth.lean)

## The three cells that must match

All displayed words read **west to east**. At age $A$, suppose the ten sites beginning at $b$ read `1000111100` or `1000111010`. Write $H$ for the number of preceding gates being tested, with $0\le H\le A$. The gate on row $A-j$ begins at $b-4j$. All $H$ earlier gates read `10001` **if and only if**, for each $1\le j\le H$, the three cells beginning there read `100`. When they match, the next row after the terminal gate has at least $3(H+1)$ alternating cells ending in black at $b+3$. The statement allows an arbitrary initial row and sets $b=-5$ to reach the fixed site $-2$. [Kernel proof](Interior.lean)

To prove this, recover inputs from east to west. An output bit $y$ and the two already known inputs $c,e$ give the western input $y\oplus(c\lor e)$. For each of the two terminal words and each of the four possible incoming pairs, this inversion forces `01` at the eastern end of the previous gate. Adjoining the western triple `100` completes that gate and returns one of the same two terminal words. Induction gives the equivalence. The first gate produces the three central outputs `101` regardless of its western neighbor. Each later gate adds three cells by the preceding one-tick gain theorem. [Inverse and induction](Interior.lean)

## How long the center can conceal a change

Fix the actual singleton outside a finite birth interval. For a terminal at $(A,b)$ the westernmost ancestors of the ten measured cells fill $[b-A,b-A+9]$. The three measured cells $j$ ticks earlier have westernmost ancestors in $[b-A-3j,b-A-3j+2]$. These intervals are disjoint and consecutive. Any assignment of the ten terminal bits and the $3H$ earlier readings can be produced by exactly one choice of the initial bits on their union. At $b=-5$ and $A\ge5$ this entire interval lies west of the initial black cell. [Birth-word construction](Pivots.lean)

The reason is left-permutivity. With every birth cell east of $p$ fixed, flipping the cell at $p$ flips any reading whose leftmost ancestor is $p$. Readings with leftmost ancestor farther east are unchanged. Choose birth bits from east to west. For uniqueness, the rightmost differing birth bit would force unequal readings. This argument uses the kit's established light-cone and left-edge sensitivity theorems. [Official source](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5fb591588cfa869bfdc47946799b5ddd70a903d1/lean/Ruliology/CellularAutomata/Rule30LightCone.lean)

There is a quantitative consequence for any chosen earlier triple at $b=-5$. Set $N=A+3j+5$. Changing only birth sites $-N,-N+1,-N+2$ can prescribe that triple while preserving all shallower gates, the terminal word, and the center through age $N-3$. If the triple changes, the center **must** differ at one of ages $N-2,N-1,N$. Until then the three sites are outside the center's light cone. The following three center readings have respectively those three sites as their westernmost ancestors, in reverse order, and distinguish all eight possible birth words with the exterior fixed. The genuine singleton has `000` at those birth sites. The existence of the other seven choices bounds what could be deduced from the preserved observations alone. [Three-tick detection proof](Pivots.lean)

## Genuine singleton controls

| Terminal age | Sites $-5$ through $+4$ | Previous age | Sites $-9$ through $-5$ | Earlier gate |
|---:|---|---:|---|---|
| 1537 | `1000111100` | 1536 | `11001` | absent |
| 6841 | `1000111100` | 6840 | `10001` | present |

The site immediately west of the terminal word is also black at both visits. A separate singleton trajectory has three consecutive gains. Its exact checkerboard widths and endpoints are $(1,-14),(4,-10),(7,-6),(10,-2)$ at ages 7220 through 7223. These bounded controls use the kit's packed-row correctness theorem. [Lean witness](Witness.lean) · [Independent integer evolution](reference.py)

This route still needs a singleton-specific existence proof. One sufficient result would give arbitrarily large $H$ and some terminal age $A\ge H$ at $b=-5$ with one of the two ten-cell words and every prescribed earlier triple equal to `100`. More general histories could reach unbounded width through gains interrupted by holds. The counterexample above defeats an inference from the ten-cell word to even the first earlier gain. The three-tick detection theorem compares *different initial rows*. A prize proof requires mismatches between two ages of the *same* singleton.

## Reproduction

Run `./replay.sh /path/to/Rule30PrizeKit` and `python3 reference.py` from this directory. Two fresh assemblies were checked against the recorded official kit revisions on one host with Lean 4.35.0. Each transcript records the partial-claim verdict, standalone kernel replay, assembled source digest and audit of every transitive axiom. The prize target remains unproved. David Boyd (Bropdrop) directed the research and authorized preservation. OpenAI Codex developed and checked this extension. The light-cone and left-permutivity ingredients are prior work. [First replay](evidence/official-5fb5915.log) · [Second replay](evidence/official-c8d7315.log) · [Independent fixed readings](evidence/reference.log)
