# RULE30-003 — Can a periodic center come from the singleton?

Wolfram Prize Problem 1 remains open in this study. Two different whole-line Rule 30 configurations exhibit perpetual center synchronization with genuine neighboring discrepancies. One even has the singleton's exact initial right half, including the origin. The positive result is a finite condition that forces an extra initial black cell beyond the singleton's expanding left edge. The condition concerns the right-neighbor response to a proposed center history. Proving that every periodic proposal must reconstruct such an extra cell would settle the prize.

## Recovering the row from a proposed future

Write $u(t,i)$ for the actual single-black-cell evolution on the infinite line. Start at any age $T$ and prescribe an arbitrary future center $b(0),b(1),\ldots$. Keep the actual values at all positive sites. The proposed center drives the right half forward autonomously. The identity

$$
u(t,i-1)=u(t+1,i)\mathbin{\oplus}\bigl(u(t,i)\lor u(t,i+1)\bigr)
$$

then recovers the column immediately to the left. Iterating recovers the entire initial row, denoted by $X_b$. Here the identity concerns any proposed evolution as well as the actual one. Existence and uniqueness of this construction are supplied by the prize kit's `Rule30Realization`.

**Finite inverse.** For every $n$, the proposed and actual center readings agree through relative time $n$ if and only if $X_b$ agrees with the true age-$T$ row at depths $0,\ldots,n$ to the left. One direction is radius-one causality. Conversely, the reconstructed bit at depth $j$ uses only the first $j+1$ readings and the fixed initial right half. Thus $T+1$ matching readings determine every site from $-T$ rightward, including the black left edge. Every true site strictly left of this edge was white. The formal statements are `rebuilt_prefix_iff` and `exterior_black_iff`.

**Exact prize correspondence.** For every $T$, positive $P$, and $P$-periodic word $b$ passing that finite test, ask whether $X_b(-k)=1$ for some $k>T$. This universal assertion is equivalent to the official `Problem1`. An extra black cell certifies disagreement with the actual center. Conversely any future disagreement forces an extra black cell because agreement at all initial sites would give identical evolutions. A genuine periodic tail would therefore realize precisely a candidate with the entire exterior white. See `problem1_iff_black_outside_edge`.

**Where the first error goes.** Let $k$ be the smallest exterior black depth. The rightmost discrepancy between the two rows is initially at $-k$. After $n$ ticks it is exactly at $n-k$. All cells strictly to its right still match, while at its successor the center and right inputs match and the left inputs differ. Induction uses left-permutivity at every step. The first center error occurs at relative time $k$. The actual bit on this moving line is the singleton's right diagonal of depth $T+k$. Its kit-certified dyadic period gives a signed observation arbitrarily late. Whenever $2^{T+k}$ divides $T+n$, the actual bit at $n-k$ is white and the candidate bit is black. This is a global spacetime distinction once an extra ancestor is known. See `first_exterior_record` and `dyadic_record`.

There is no depth bound uniform in the candidate's period even at fixed $T$. For any prescribed $k>T$, repeat a word of length $k+1$ comprising the first $k$ true readings and the complement of the next. Finite inversion puts its first extra black cell exactly at depth $k$. The construction gives a period without asserting minimality. Period-dependent bounds remain possible. See `prescribed_exterior_depth`.

## A finite obstruction using the expanding boundary

Let $r(s)$ denote site $1$ in the right half driven by $b$, and put $h(s)=b(s)\lor r(s)$. Both series are available using the actual initial right half and the proposal alone. Fix any $M\ge T$, and suppose that at relative ages $x<y$

* the two center windows agree at offsets $0\le s\le M+y$, and
* the two masked windows for $h$ agree at offsets $0\le s<M+y$.

Then **some $M<k\le M+2y$ has $X_b(-k)=1$**, provided $b$ passed the initial $T+1$ comparisons. This is `repeat_forces_exterior_band`.

To prove it, truncate the reconstruction to white strictly left of $-M$. If the entire indicated band were white, the truncation would agree with the original reconstruction from $-(M+2y)$ rightward. Their center and right-neighbor readings would agree through relative time $M+2y$. The truncated row is finite and still black at $-T$, so it has a leftmost black cell at some $\ell\in[-M,-T]$. At relative age $y$ its left edge is $\ell-y$. The same site is strictly outside the growing row at age $x$. Yet the center and masked windows reconstruct identical bits at that site at both ages. Indeed the required reconstruction depth is $y-\ell\le M+y$, and the observations extend far enough at both ages. This contradicts the black edge at the later age. The last comparison uses the kit's finite masked form of Jen's argument.

If both $b$ and $h$ are eventually periodic, choose a common start $B$ and a common positive period $Q$. Applying the theorem with $x=B$ and $y=B+Q$ places an exterior black ancestor in every depth interval $M<k\le M+2(B+Q)$. This gives bounded gaps in the reconstructed black exterior. The true age-$T$ singleton row has an entirely white exterior. The remaining difficulty is forcing even one exterior black ancestor from periodicity of **the center alone**. The driven right response can supply different bits at white phases. No theorem here guarantees a sufficiently long repeated masked window, and bounded-length repetitions from the pigeonhole principle need not attain the required length $M+y$.

## Counterexamples and what survives them

* **Perpetual cancellation.** Take the kit's periodic-left ether joined to its certified finite-right wall. The center alternates, and the right-neighbor lag-two discrepancy is one on every tick. On every white-center tick the left discrepancy is also one, so the discrepancies cancel. On every black-center tick the left discrepancy vanishes and the right is masked. The seed is white beyond site 19 to the right. The same-orbit statement holds for every time. Truncating below $-N-3$ yields a finite nonzero seed with the identical observations through every tick $t\le N$, including the later readings at $t+2$. Each horizon permits a different seed. See `right_finite_perpetual_cancellation` and `finite_cancellation_shadow`.
* **Even the exact initial right half is insufficient.** Prescribe alternating black and white readings at age zero and fix the singleton's entire strictly positive half to white. The reconstruction agrees at every $i\ge0$, yet requires a black cell at $-1$. It alternates at the center forever. For every $a\ge146$ there is $a\le s\le a+4$ such that at time $2s+1$ its center is white and both lag-two neighbor discrepancies are one. The proof relates the reconstructed right evolution to the kit's certified empty-input driver and uses its bounded gaps between black samples. Its discrepancy with the actual singleton persists at $i=n-1$ for every $n$. Left finiteness of this particular alternating reconstruction is not decided here. See `empty_right_ancestry` and `empty_right_recurring_cancellation`.
* **The singleton itself cancels locally.** Its triples at ticks 6 and 10 are 000 and 101. The two next center bits are both zero. Thus the single seed also requires an argument spanning more than one update. See `singleton_local_cancellation`.

## Discrepancies across bonds and time blocks

Use $d,e,f$ for left, center and right lag-$P$ discrepancies and $c,r$ for the earlier center and right bits. Over the binary field the next center discrepancy is
$$
d\oplus(1-r)e\oplus(1-c)f\oplus ef.
$$
Equivalently it is $E\oplus g e$, where $E=d\oplus(1-c)f$ and $g$ is the complement of the later right bit. Iteration over any time block weights each earlier $E$ by the product of the subsequent gates. For the singleton, an eventually silent $E$ is equivalent to eventual agreement at that lag. A later right black bit resets any preexisting discrepancy, using the kit theorem that no fixed column is eventually constant. Thus cofinal occurrence of either of the two requested events is exactly the official prize, including arbitrary transients.

Under hypothetical periodicity, the first discrepancy at depth $-1-k$ on the left fixes the waiting time $k$ to the next white-center discrepancy at the right neighbor. Under agreement on the interior of a symmetric spatial interval, its two endpoint discrepancies can cancel at the earliest center arrival only if a differing right endpoint traverses a diagonal of white receivers when the left endpoint differs. For every width $W>0$, period-aligned times can also be found whose rows agree throughout $[-W,W]$ but acquire different values at $W$ one tick later. The proof bounds the separation by a multiple of the proposed period and does not force that difference through the remaining $W$ sites. The baseline white-phase result extends to all positive period multiples at one common phase, with equal, nonperiodic discrepancy streams on the two flanks. These constraints explain how complicated neighboring histories could remain synchronized. None excludes that possibility for the singleton.

## Provenance and reproduction

Bropdrop / The Wolfpack directed the investigation. OpenAI Codex developed the present formal arguments and performed both replays. RULE30-001 and RULE30-002 supplied the retained partial theorems. Existing Wolfram kit contributors supplied the definitions, reconstruction, masked-window, ether-wall, gate and diagonal theorems. The finite band and counterexample statements above are deductions from those foundations. The literature reviewed includes Jen on periodicity and Rowland on local nested structure. Existing verified work covers the local divided difference, finite masked windows, bounds for white runs beside two periodic columns, repeating observations, and masked forks. The registry and source links record dated comparisons and contributor names. Historical priority beyond those comparisons is undetermined. [Source records](evidence/sources.json) · [Official kit](https://github.com/WolframInstitute/Rule30PrizeKit) · [Jen](https://doi.org/10.1007/BF01010579) · [Rowland](https://ericrowland.github.io/papers/Local_nested_structure_in_rule_30.pdf)

Install Git, elan, Python 3 and standard GNU shell utilities. From this directory, with the two sibling baseline directories present, run the following in an environment with room for Mathlib. The pinned kit's setup downloads its dependencies.

```sh
sha256sum -c SHA256SUMS
git clone https://github.com/WolframInstitute/Rule30PrizeKit.git /tmp/wolfpack-rule30-kit
git -C /tmp/wolfpack-rule30-kit checkout --detach 5fb591588cfa869bfdc47946799b5ddd70a903d1
sh /tmp/wolfpack-rule30-kit/setup.sh
./replay.sh /tmp/wolfpack-rule30-kit
```

The replay assembles the three studies as one module, checks both baseline manifests, compiles the source, invokes the official checker in partial mode, runs standalone `leanchecker`, audits every local kernel declaration transitively, and reproduces the finite examples. The two saved final runs used separate kit checkouts and fresh module builds on the same machine. They share the toolchain and may share dependency caches. Both passed all 76 nominated theorems, including 34 from this study. All 541 local declarations passed the audit. The only transitive axioms were `propext`, `Classical.choice` and `Quot.sound`. The checker reports zero official prize targets proved. [Primary replay](evidence/replay-primary.log) · [Independent checkout replay](evidence/replay-independent.log) · [Baseline integrity](evidence/baselines.json)
