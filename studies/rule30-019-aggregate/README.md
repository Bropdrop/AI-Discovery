# RULE30-019 · Eliminating one infinite source channel

Assume that the singleton center has period $P>0$ from age $T$. Choose an even cutoff $B\ge\max(T,2)$ and a dyadic stride $q\ge B-1+P$. Under this hypothesis, the entire future contribution of the bond at $x=-1$ has zero RULE30-019 filtered readout, including its startup transient. The other bonds would have to reproduce $H(n)=g(n+1)+g(n)$ exactly. Here $g$ is the additive center trace from a bit at $-1$. This removes one infinite family of genuine emissions. The nonperiodicity of the aggregate error remains unresolved. [Formal proof](Aggregate.lean) · [Filter definition and controls](../rule30-019/README.md)

At site $-1$ the actual quadratic source equals $c(t)(1-c(t+1))$, the indicator of a black-to-white center transition. The assumed period makes this source periodic throughout the post-cut interval. Write $W(t)$ for the field it drives from zero in $t$ ticks after $B$. Splitting the sum at $P$ gives
$$
W(P+t)+W(t)=L^t W(P).
$$
The first $P$ emissions are the startup packet $W(P)$, supported on $[-P,P]$. At the first sample the relative age is $o=q+1-P-B$. The packet $L^oW(P)$ lies within radius $P+o=q+1-B<q$. Frobenius sampling at stride $q$ therefore sees only its center on the coarse lattice. The corresponding additive center trace is constant by reflection; taking the difference of consecutive samples kills it. This deals explicitly with the startup packet that remains after differencing a periodic drive.

Lean also verifies that the remaining field evolves with the actual source $Q_t(x)$ at every site except $-1$, where its forcing is zero. Its four-reading filter must equal $H$ at every sample under the period assumption. The proof gives no periodicity bound or independent discrepancy for the sum over the remaining sites. The positive-age single-emission obstruction from RULE30-019 applies to individual complete spatial rows and is consistent with the cancellation of this whole temporal column of emissions.

## Testing a match modulo eventual periodicity

Let $E_{q,B}=F_{q,P}J_B+H$ be the aggregate error, with $J_B$ the complete future-source center signal. For admissible even cutoffs $B,B'$ at their respective strides, the exact relation is
$$
E_{2q,B'}(n)=E_{q,B}(2n+1)+E_{q,B}(2n+2).
$$
Indeed $E_{q,B}=F_{q,P}c$ by RULE30-019. The two adjacent stride-$q$ differences on the right telescope to the stride-$2q$ difference. If $E_{q,B}$ has eventual period $p$, the right side also has eventual period $p$. Thus doubling the stride or changing the admissible even cutoff cannot break an existing match modulo eventual periodicity. For fixed $P$, failure of such a match at any admissible stride would imply failure already at the smallest admissible dyadic stride. No proof of that failure was found for the actual singleton.

David Boyd (GitHub Bropdrop) directed the investigation. OpenAI Codex derived and formalized this follow-up. Run `bash replay.sh /path/to/Rule30PrizeKit` with either pinned kit revision in the script. [Verification logs](evidence/) · [SHA-256 manifest](SHA256SUMS)
