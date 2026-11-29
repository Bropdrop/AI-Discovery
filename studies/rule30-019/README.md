# RULE30-019 · A four-reading temporal filter for the singleton center

Fix a proposed period $P>0$ and a dyadic stride $q\ge P$. Let $\Delta_p f(t)=f(t+p)+f(t)$ over the binary field. For $v=q(n+1)+1-P$ define
$$
F_{q,P}f(n)=f(v)+f(v+P)+f(v+q)+f(v+q+P).
$$
These are four ordinary observations of the input sequence. A center with eventual period $P$ gives zero for every sufficiently late $v$.

Let $g(n)$ be the Rule 150 center trace from a single bit at site $-1$, and put $H(n)=g(n+1)+g(n)$. For every even cutoff $B\ge2$ with $B-1+P\le q$, the **actual** Rule 30 center satisfies
$$
F_{q,P}c(n)=H(n)+F_{q,P}J_B(n).
$$
Here $J_B(t)$ is zero before absolute age $B$ and then records the total center contribution of all genuine emissions beginning at age $B$. The function $H$ has no eventual period. The future term can equal it at individual observations. Whether it can track it at all sufficiently late observations remains unresolved. [Lean theorems `actual_filter`, `signature_nonperiodic`, `actual_masking`, and `required_tail`](Filter.lean)

## What the filter extracts

For a finite field $z$, set $G_z(t)=(L^t z)(0)$, where $L$ is Rule 150. Each equal pair at $-j,j$ cancels at the center for all time. The initial center bit of a symmetric field is constant under $L$. A canonical representative on the negative half-line places $z(-j)+z(j)$ at $-j$ for $j>0$ and zero elsewhere. Then $G_z$ is the trace of that representative plus $z(0)$. This works in characteristic two, where division by two to project onto a reflection eigenspace would be invalid.

Suppose the outermost unequal pair of $z$ has radius $s$. In one additive step it moves to radius $s+1$. After applying lag $P$, the new initial field $L^Pz+z$ has outermost unequal pair at $s+P$. Choose $q=2^k\ge s+P$ and evolve a further $q-s-P$ steps. The outermost unequal pair now has radius exactly $q$. The identity $G_y(qn)=G_{D_q y}(n)$ for $D_qy(x)=y(qx)$ follows from Frobenius. It places this unequal pair at coarse radius one. Farther pairs are equal, so the sampled trace is $g(n)$ plus a constant. Taking the difference of consecutive coarse readings removes the constant. This construction also applies to any asymmetric completed block from RULE30-018 by measuring its radius relative to its cutoff and choosing that sampling phase. No spatial measurement of the live center sequence is required.

For an even singleton age $B$, the radius is exactly $s=B-1$. The two extreme sites are black; one step inward the western site is black and the eastern site is white. The linear image of the original singleton is symmetric, so the accumulated sources up to age $B$ have exactly the same unequal pairs as the actual row. With this radius the absolute sampling phase is $q(n+1)+1-P$ for every such $B$. Splitting the genuine evolution at $B$ gives the displayed identity. An explicit description from RULE30-007 is $g(n)=v_2(n+1)\bmod2$. The Lean nonperiodicity proof here uses finite-field asymmetry and temporal differencing. [Long-block theorem](../rule30-018/README.md) · [Valuation formula and attribution](../rule30-007/README.md)

## Why the later emissions resist this filter

At positive age $a$, the genuine source $Q_a(x)=u(a,x)u(a,x+1)$ has its outermost unequal pair at radius $a$ and enters the field at absolute age $a+1$. Consequently all emissions with $a+P\le q$ yield **the identical filtered sequence** $H$, including its phase. An odd number of these early sources survives, and an even number cancels exactly.

For any later age $a$, restart the calculation at coarse index $M$ so large that $v_M=q(M+1)+1-P\ge a+1$. Immediately before sampling, the initial asymmetric radius of the lagged field has advanced to
$$
a+(v_M-a-1)+P=(M+1)q.
$$
The unequal pair lands on the sample lattice at coarse radius $M+1$. The sampled trace is therefore nonperiodic; its next temporal difference is nonperiodic as well. The same proof works for **any finite odd-sized selection** of true emissions, however late, read after their common cutoff. RULE30-017 supplies the outer unequal pair for the aligned packet. Before the last cutoff its zero-extended packet can differ from the original partial history, which affects only finitely many filtered samples. [Theorems `early_emission`, `every_emission` and `odd_groups`](Filter.lean)

This gives a limitation on this filter: it cannot make the infinite future harmless by making its rows, or finite odd-sized groups of rows, individually periodic. Collective cancellation remains possible. The actual four-bit source law forbids a birth at a site with a source there or immediately west on the preceding tick. This excludes the old artificial two-tick field reset. It does permit the genuine cancellation at ages 6 and 7. The proof uses the true quadratic source for the signal and the endpoint signature; it does not treat the later emissions as independently selectable. [Birth rule and genuine silent packet](../rule30-018/Blocks.lean)

## Controls and the open implication

* At $q=4,P=1,B=2,n=0$, the actual center readings at ages $4,5,8,9$ are all one. The filter gives zero, the extracted signature gives one, and the actual future term gives one. This refutes an identity omitting the future. A finite mismatch cannot settle eventual tracking.
* The packet from ages 6 and 7 has five reflected pairs and a white center. Once both emissions have occurred its center trace vanishes forever. At $q\ge7+P$ both early emissions produce identical signatures and cancel. The preserved artificial paired reset also cancels its field completely after each pair.
* The singleton centers in additive Rules 150 and 102 are constant. The filter gives zero on both. In Rule 150 the original singleton is symmetric. Rule 102 keeps its right half empty and its center black. Historical singleton cancellation, delayed-pulse, and silent-trial controls were replayed. [Control transcript](evidence/controls.log)

Under eventual period $P$ the exact remaining requirement is $F_{q,P}J_B(n)=H(n)$ at every sufficiently late sample for every admissible even cutoff and stride. Ruling this out for one suitable choice per proposed period and transient would prove the prize theorem. Neither the true birth constraints nor the block-composition law so far exclude it. Research is suspended here. No prize submission was made.

David Boyd (GitHub Bropdrop) directed the investigation. OpenAI Codex derived and formalized the results. Run `bash replay.sh /path/to/Rule30PrizeKit` with a revision accepted by the script. The verification records cover the official partial checker, standalone Lean 4.35.0 kernel replay and a transitive axiom audit in separate kit checkouts on the same host. [Records](evidence/) · [SHA-256 manifest](SHA256SUMS)
