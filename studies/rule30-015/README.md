# RULE30-015 · Common-packet cuts and sharp finite separation

For the two preserved control pairs, an exact nonlinear bond identity supplies the one additional equation needed to isolate the western coordinate by relative tick $B=2^j+1$. This meets the light-cone lower bound. We also give an exact backward recursion for the common kernel when spatial sites may use either valid linear expansion of the Rule 30 difference. The recursion covers arbitrary finite horizons. No universal witness for all exponent progressions was found. [Lean proofs](Cuts.lean)

## Which restart equations are independent?

Fix the two actual starting ages $A,B$. Write $P_s$ for their frozen linear transfer through $s$ ticks. For any initial trial $z$, observing $P_s z$ after another $t$ ticks with the continued backgrounds gives exactly $O_{s+t}z$. Thus for **any** set of restart windows the pulled-back intersection is precisely the kernel intersection over the union of the sampled absolute times. Sampling the same time twice adds no rank. The western signature and eastern gate closures from RULE30-014 can simplify a pulled-back row. Treating a transported trial as a fresh free input can change the rank calculation. See `common_windows` and the [parent transfer identity](../rule30-014/Contact.lean).

## One independently testable spatial equation

At relative tick $s$, let $a_x=u(A+s,x)$, $b_x=u(B+s,x)$, and $d_x=a_x+b_x$. All sums below are in the binary field. The baseline update on a trial field $v$ is
$$Lv(x)=v(x-1)+(1+a_{x+1})v(x)+(1+b_x)v(x+1).$$
Interchanging $a,b$ in these two coefficients at site $x$ changes just that output by
$$W_{s,x}(z)=d_{x+1}(P_s z)(x)+d_x(P_s z)(x+1).$$
Both expansions give the true nonlinear evolution on the actual initial difference: at every tick its $W$ is zero by commutativity. An arbitrary trial can have $W=1$. The coefficients come from the same two unmodified singleton histories in both experiments. The kit supplies the general freedom to redistribute the quadratic term. [Official divided-difference results](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5fb591588cfa869bfdc47946799b5ddd70a903d1/lean/Ruliology/CellularAutomata/Rule30DividedDifference.lean)

The difference between the two trial fields immediately after switching is $W_{s,x}(z)e_x$. Therefore the XOR of two later readings, using identical subsequent transfers, is exactly this bond functional times the impulse response from $x$ to the center. This is an identity on the **original** trial, including contributions that start arbitrarily far from the cut.

* For $x\le0$ the reading at absolute tick $s+1-x$ recovers $W$ exactly. The shortest right-moving path is unique and its coefficient is always one.
* For $x>0$ the shortest inward path also is unique. Its coefficient is the product of the chosen right-input gates. At each step that gate can use either background center. Some choice recovers $W$ at tick $s+1+x$ **if and only if** no destination along that path is black in both backgrounds at its update tick. This criterion applies to the earliest arrival. It leaves later routes open. At the center itself, if the proposed periodicity makes the two readings equal, the last gate passes precisely when their common color is white.

These statements are `bond_readout`, `cut_pullback`, and `eastern_visibility`. A cut is an extra test of physical consistency for trials; it can increase the fixed-operator row rank when it rejects a trial in that operator's kernel.

## Removing the enumeration of switches

Let $K'$ be the space of trial fields with silent readings under every allowed continuation through the remaining horizon at the next epoch. A trial $z$ at the current epoch is silent through the whole horizon under every choice exactly when

1. $z(0)=0$,
2. $Lz\in K'$, and
3. $e_x\in K'$ at every bond where $d_{x+1}z(x)+d_xz(x+1)=1$.

The empty set of switches gives condition 2. Switching only site $x$ and subtracting the empty-set outcome gives condition 3. Conversely, arbitrary switches change $Lz$ by a sum of precisely these unit inputs. Closure of $K'$ under addition proves sufficiency. Only finitely many sites can enter a finite observation cone. Induction proves the recursion for every horizon. For the actual packet, membership is exactly silence of the physical center comparisons. [Theorems `remove_switches`, `kernel_recursion`, and `physical_kernel`](Cuts.lean)

Equivalently, a backward basis calculation at one epoch needs the center row, the ordinary pullbacks of a basis of future rows, and one local bond row at each site where some future basis row has a nonzero coefficient. To see this, subtract the two pullbacks of that future row that differ in their choice at that one site. Conversely all pullbacks lie in the span just described. Intermediate rows must retain the full light cone until they have been pulled back to the desired input interval. This calculation separates a possible new constraint from an actual rank increase.

## Sharp controls

Let $T$ denote the listed set of ordinary observation ticks. In each case Lean proves, coordinate by coordinate on the **whole** packet interval, that
$$\sum_{t\in T}O_t+W_{s,x}=e_{-B}.$$

| $(i,j)$ | $T$ | $(s,x)$ | Fixed-operator minimum | Minimum with the spatial check |
|---|---|---|---:|---:|
| $(1,3)$ | 5, 8, 9 | $(6,1)$ | 16 | 9 |
| $(2,4)$ | 2, 3, 5, 6, 7, 8, 11, 12, 15, 17 | $(1,-15)$ | 18 | 17 |

For $(1,3)$ the bond reads $(P_6z)(1)$, since the two discrepancy bits there are $0,1$. The baseline inward gate is closed. The alternate gate is open and the bond can be read at tick 8. The two control centers already differ at the gate time, so this particular opening supplies no guarantee under a hypothetical periodic center.

For $(2,4)$ the western bond equals $z(-16)+z(-15)+z(-14)$. More generally the same translated three-site formula holds for odd $B$ and $A+4<B$, by the second, third, and fourth left diagonals. The preserved trial supported on $\{-17,-16,6\}$ has bond value one while *all* its fixed observations through tick 17 vanish. This proves independence from the entire earlier fixed row space, including all ordinary restart windows contained therein. The earlier six-cell trial likewise certifies the fixed-operator barrier for $(1,3)$. The actual packet has bond value zero and western bit one in both cases, so the XOR of the listed ordinary center comparisons is one.

For any allowed choice of coefficients, an observation before tick $B$ has zero coefficient at $-B$ by finite propagation. Hence no combination of such observations can isolate that coordinate over arbitrary trials. The new lower bound concerns edge isolation, not the first inequality of actual center bits. The fixed-operator minimality certificates stand as proved. [Parent certificates](../rule30-013/Separation.lean)

At horizons 9 and 17, respectively, the baseline ranks are 10 and 18. Applying the backward recursion with all local choices gives ranks 16 and 33 on packet dimensions 19 and 35. These numerical ranks are reproducible Python results. The two displayed isolations, the causal lower bound, the kernel recursion, and both actual center parities are kernel-verified. [Rank calculation](controls.py) · [Control transcript](evidence/controls.log)

## Remaining obstruction and preservation

For every onset $M$ and $d>0$, the missing result is a suitable pair $M<i<j$, congruent modulo $2d$, with an odd actual readout. Edge isolation in the enlarged row space would suffice. All added bond rows annihilate the actual packet, so they alone cannot supply the required one. The missing independence is between ordinary center information and the eastern degrees of freedom remaining after these physical constraints. No bound on rank or guaranteed edge separation has been proved uniformly over the required progressions. Research is suspended at this partial result.

David Boyd (GitHub Bropdrop) directed the investigation. OpenAI Codex derived and formalized the results. All 19 earlier public manifests matched the local copies and all 233 listed entries passed SHA-256 checks. Reproduce with `bash replay.sh /path/to/Rule30PrizeKit` and `python3 controls.py`. The official partial checker, standalone kernel replay, and transitive axiom audit used two separate pinned kit checkouts on the same host with Lean 4.35.0. Direct predecessor source hashes are checked by the script. The controls include the delayed pulse, both old silent-trial certificates, the additive rules, and historical singleton cancellation cases. Rule 150's reflection symmetry, for example, makes mirrored boundary pulses indistinguishable at the center. No submission was made. [Baseline](https://github.com/Bropdrop/AI-Discovery/tree/35c50843273a0faf8bbb62d85335f9c2c513c214/studies/rule30-014) · [Primary replay](evidence/primary.log) · [Separate checkout replay](evidence/independent.log)
