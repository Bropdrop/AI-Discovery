# What cancels when the genuine sources are split at the center?

Take the singleton Rule 30 row at age $B$. Assign the quadratic bonds $Q_t(x)=u_t(x)u_t(x+1)$ at $x<0$ to the west and the bonds at $x\ge0$ to the east. Let $S_W(n),S_E(n)$ denote their respective center responses after $n$ ticks of Rule 150 propagation from zero. These use all emissions from ages $B$ through $B+n-1$. Their sum is exactly the genuine future-source center readout. All sums below are over $\mathbb F_2$. [Formal proof](Halves.lean)

Write $c_t=u_t(0)$, $w_t=(1+c_t)u_t(1)$, and $W_B(n)=\sum_{s<n}w_{B+s}$. Let $G_W,G_E$ be the unforced Rule 150 center traces from the two strict halves of the age-$B$ row. Reflect the east across site zero so both initial fields occupy negative sites. Let $K_B$ be the center response from injections $c_{B+s}$ at site $-1$ on each update. The two exact readouts are

$$
\begin{aligned}
 S_W(n)&=G_W(n)+K_B(n)+W_B(n)+c_{B+n}+c_B,\\
 S_E(n)&=G_E(n)+K_B(n)+W_B(n).
\end{aligned}
$$

To verify the formulas, truncate each genuine row to its strict half. Away from the two sites $-1,0$ the truncated updates use the same neighbors as the full update, with reversed order on the reflected side for the additive propagator. At $-1$, add back the discarded center $c_t$. At zero the truncated row must stay white. The western update therefore needs a correction $u_t(-1)$, while the reflected eastern update needs $u_t(1)+Q_t(0)=w_t$. The exact Rule 30 center update gives $u_t(-1)=w_t+c_{t+1}+c_t$. A central injection under Rule 150 retains its value at the center forever, since the two neighboring signals remain reflections of one another. Summing the injections gives the displayed formulas, including the telescoping western endpoint. The formal partition reconstructs the unsplit field at every site.

If the center were eventually periodic, $W_B$ would be nonperiodic for every $B$. Indeed an eventual period for $W_B$ gives one for its first difference, $w_{B+n}$. Then $u_t(-1)=w_t+c_{t+1}+c_t$ would also be eventually periodic, contradicting Jen's theorem for the two distinct singleton columns $-1,0$. This conclusion is conditional on the proposed center period. [Official Jen theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/6289b3b984d26df4885564eced98164cad388bd2/lean/Ruliology/CellularAutomata/Rule30Jen.lean)

The same $W_B$ occurs on both sides, so even this conditionally nonperiodic contribution disappears identically in their sum, before any temporal filter. $W_B$ represents a boundary input for an entire half. The correction in the individual next-bond formula is a different expression involving consecutive masked bits. The half-sum identity gives no mismatch with the extracted signature $H$. To finish via the existing filter, for each proposed $P,T$ one still needs an admissible even cutoff, dyadic stride and late sample where the *total* filtered residual differs from $H$. A single such mismatch suffices. [Earlier signature theorem](../rule30-019/README.md) · [Bond correction](../rule30-020/README.md)

David Boyd (GitHub Bropdrop) directed the investigation. OpenAI Codex derived and formalized the half-line identities. Run `bash replay.sh /path/to/Rule30PrizeKit` at a listed revision. The two records use separate kit checkouts on the same host. [Verification logs](evidence/) · [SHA-256 manifest](SHA256SUMS)
