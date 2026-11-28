# RULE30-012 · Eliminating the western interior

David Boyd (GitHub Bropdrop) directed the investigation. OpenAI Codex derived and formalized these partial results. Wolfram Prize Problem 1 remains unresolved here.

For every pair of exponents $i<j$ with $j\ge3$, set $A=2^i+1$, $B=2^j+1$. A linear combination of the center comparisons at ages $A+k,B+k$ for $0\le k\le B$ has exact readout

$$1\; + \sum_{1\le x\le B-2} V(x)\,[u(A,x)+u(B,x)] \qquad (\bmod 2).$$

The leading one is the black western boundary. Every other western coefficient vanishes. The coefficients at the two easternmost sites vanish too. At eastern depths $3$ through $j$, the packet bits themselves are zero. The construction permits every exponent gap and uses no numerical cutoff. The eastern sum can be odd on the actual singleton. [Lean source](Eliminate.lean)

## Why the observations share one packet

Fix the two singleton rows at ages $A,B$. The packet $z(x)=u(A,x)+u(B,x)$ has support in $[-B,B]$ and $z(-B)=1$. At relative tick $s$ abbreviate the early and late cells by $a_x$ and $b_x$. Expanding the difference of the two Rule 30 updates gives the linear operator

$$L_s h(x)=h(x-1)+(1+a_{x+1})h(x)+(1+b_x)h(x+1).$$

The cross terms cancel on the actual difference. Thus, with the same frozen pair of backgrounds, propagating $z$ computes the true center difference at **every** observation age. Propagating a unit input at $x$ instead computes the coefficient $O_k(x)$ of that original packet coordinate in observation $k$. Finite superposition gives the actual readout. There is no separately estimated overlap term. This use of the divided difference builds on the kit's two-background identity. [Official divided difference](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5fb591588cfa869bfdc47946799b5ddd70a903d1/lean/Ruliology/CellularAutomata/Rule30DividedDifference.lean)

## Elimination and the two eastern sites

The coefficient $O_k(-k)$ is one. There is exactly one path from that site to the center in $k$ ticks and each step has coefficient one. Every earlier observation has zero there by finite propagation. Start with $O_B$. Descend from $k=B-1$ to zero, adding $O_k$ exactly when the current coefficient at $-k$ is one. This clears that site while preserving all more distant western coefficients. The same row operations act on the observations, so if all comparisons vanish, their combination vanishes. Theorems `eliminated`, `clear_sound`, and `silent` check these facts.

For the eastern side, fix $h=B-2$. At site $h$ the late row is black at both ages $B$ and $B+1$. Indeed the official right-diagonal clock reduces those two bits to $R_2(1)$ and $R_3(2)$, both black. The right-input coefficient at $h$ is therefore zero for the first two ticks. An input strictly east of $h$ can first affect $h$ at tick three or later. Reaching the center then takes at least $h$ more ticks, so no such input affects any observation through tick $B=h+2$. This proves a coefficient-level erasure for **all** the observations being combined. At depth $3\le l\le j$, the same clock gives $R_l(B)=R_l(1)=0$, and site $B-l$ lies outside the younger row. These contributions vanish because their initial values are zero. The site $B-2$ itself can contribute. See `shutter`, `east_strip`, `dyadic_collar`, and `residual`. [Official diagonal clock](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5fb591588cfa869bfdc47946799b5ddd70a903d1/lean/Ruliology/CellularAutomata/Rule30Diagonals.lean)

## Two adversarial controls

| Exponents | Observation offsets $k$ retained | Nonzero mask sites | Sites with both mask and packet bit one | Readout |
|---|---|---|---|---|
| 1, 3 | 0, 2, 3, 8, 9 | −9, 1, 4, 7 | −9, 1, 7 | 1 |
| 2, 4 | 1, 2, 3, 7, 8, 10, 15, 16, 17 | −17, 1, 2, 6, 8, 9 | −17, 1, 2, 6 | 0 |

The second pair refutes guaranteed survival of the western black bit under this particular elimination. Three active eastern sites cancel it. Other observation combinations can still distinguish that pair. Python reproduces the mask entries and compares their readouts to independent direct row evolution. Lean separately verifies both listed XORs of actual center observations using the official packed rows. The particular numerical mask supports were checked in Python. [Control code](controls.py) · [Control output](evidence/controls.log)

## The missing lemma

For each onset $M$ and modulus $2d$, it would suffice to find $M<i<j$ congruent modulo $2d$ for which the remaining eastern sum is even. The theorem `witness_of_even` then gives $1\le t\le 2^j+2$ with $c(t+2^i)\ne c(t+2^j)$. This is sufficient; a mismatch can also occur when the particular combination has value zero.

To see why arbitrary temporal periods are covered by the proposed quantifiers, write a putative period as $P=2^v r$ with $r$ odd. For $r>1$, take $d$ to be the multiplicative order of two modulo $r$. For $r=1$, take $d=1$. Choose $M\ge v$ large enough that $2^M$ exceeds the transient. Such $i,j$ give $P\mid 2^j-2^i$, so the assumed periodic center would make **all** of the observations equal in pairs. We have no proof that an even eastern sum must occur on each progression, or that another combination always eliminates the remaining eastern sites.

## Verification and preservation

The immutable RULE30-011 baseline was retrieved anonymously and its published SHA-256 manifest rechecked before this work. The new study is on the same branch and draft PR. From this directory, run `bash replay.sh /path/to/Rule30PrizeKit` and `python3 controls.py`. The partial-claim checker, standalone kernel replay, and transitive axiom audit ran in two separate kit checkouts on one host with Lean 4.35.0 and kit commit `5fb591588cfa869bfdc47946799b5ddd70a903d1`. The official prize target has no verified proof in this module. [Preserved parent](https://github.com/Bropdrop/AI-Discovery/tree/c56210f5a4b6a99885a369b53f1b783a0c13cd61/studies/rule30-011) · [Primary replay](evidence/primary.log) · [Separate checkout replay](evidence/independent.log)
