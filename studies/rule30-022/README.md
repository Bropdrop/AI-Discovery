# How closely would all later emissions have to track the signature?

Suppose the actual singleton center $c$ has period $P>0$ from time $T$. Fix an even cutoff $B\ge2$ and a dyadic stride $q\ge B-1+P$. Let $J_B$ be the actual future quadratic-source response at the center, and let $A=F_{q,P}J_B$ be its four-reading filter. At index $n$ the filter reads absolute times $v,v+P,v+q,v+q+P$, where $v=q(n+1)+1-P$. The existing signature theorem gives $A(n)=H(n)$ whenever $v\ge T$. All eastern and western bonds are included. [Filter and definitions](../rule30-019/README.md)

## An exact requirement on pairs of samples

For every $m\ge1$ with the earlier sample beyond the transient,

$$
A(2m-2)\mathbin{\oplus} A(4m-2)=1.
$$

To see why, let $g$ be the Rule 150 center trace from a single bit at $-1$. Sampling the even sites after an even number of additive ticks uses only the initially even sites, all white. After one additive tick the even sites carry bits at $-2,0$. On the coarse lattice this gives the original neighbor impulse and a central impulse. The latter has a constant black center under Rule 150 by reflection. Thus $g(2n)=0$ and $g(2n+1)=1+g(n)$ over the binary field. Apply both identities to $H(n)=g(n+1)+g(n)$ to obtain the flip, then apply the actual singleton signature theorem. The additive trace formula is known. The Lean proof connects it directly to the complete future-source response under the proposed period. [Formal proof](Tracking.lean) · [Earlier valuation calculation and attribution](../rule30-007/README.md)

A small actual control illustrates what the test permits. For $q=4,P=1,B=2$, the four center readings at sample zero are $1,1,1,1$ and those at sample two are $0,1,1,0$ (ages $4,5,8,9$ and $12,13,16,17$). Both XORs vanish. Since $H(0)=1$ and $H(2)=0$, the actual aggregate flips on that pair, even though the center changes from age 12 to 13. One verified pair of opposite aggregate values therefore supplies no contradiction.

## Exact distance from any periodic schedule (paper deduction)

For a comparison sequence with eventual period $r>0$, take the limiting fraction of samples on which it disagrees with $H$. The smallest possible such fraction among all binary schedules with period $r$ on a tail (a smaller least period is allowed) is

$$
\begin{cases}
1/3, & r\text{ odd},\\
2/(3\,2^a), & a=v_2(r)\ge1 .
\end{cases}
$$

Indeed $g(n)=v_2(n+1)\bmod 2$, by its recurrences. Exactly one of $n+1,n+2$ is even. For odd $r$, on each residue class modulo $r$ the relative density for the even member to have valuation $k\ge1$ is $2^{-k}$. This follows by counting the two residues modulo $2^{k+1}$ and using coprimality. The outstanding tail of valuations above $K$ has density at most $2^{1-K}$, which justifies summing the densities. Summing over odd $k$ gives $2/3$. The best constant prediction in each class thus misses $1/3$.

For $r=2^a s$ with $a\ge1$ and $s$ odd, $H$ is constant on every class for which neither $n+1$ nor $n+2$ is divisible by $2^a$. The two exceptional classes modulo $2^a$ are distinct. In each of their refinements modulo $r$, divide the divisible member by $2^a$. The quotient runs along an ordinary arithmetic progression of odd step $s$, so the relative density for its valuation to be $j\ge0$ is $2^{-j-1}$. Its parity has minority frequency $1/3$. Adding $a$ to the valuation can interchange the two colors and preserves the minority frequency. The exceptional classes occupy $2/2^a$ of all indices. Choosing the majority separately on every class attains the displayed bound. Finite transients do not affect it.

In particular, proving that for each proposed center period and onset some admissible *total* aggregate agrees with some fixed-period schedule outside a set of density zero would suffice. More generally, a disagreement density below the displayed threshold, or one equal-valued pair of the indicated form at sufficiently late samples, also suffices. No such upper bound or equal pair has been proved for the genuine aggregate at arbitrary periods and transients. The exact tracking identity permits the aggregate to realize the signature itself. The prize theorem remains unresolved.

David Boyd (GitHub Bropdrop) directed the investigation. OpenAI Codex derived the tracking bounds and formalized the paired-sample theorem. The density calculation above is a conventional proof. Only the flip and its conditional Rule 30 consequence are headline Lean claims. Reproduce using `bash replay.sh /path/to/Rule30PrizeKit`. [Checks and kernel replays](evidence/) · [SHA-256 manifest](SHA256SUMS)
