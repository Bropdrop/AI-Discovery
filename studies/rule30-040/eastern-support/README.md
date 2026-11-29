# When eastern data force infinite western support

For a black launch at age $T$, let $R$ be its row to the east, starting at site $+1$. Drive that half-line with the center clock $1,0,1,0,\ldots$. Let $u_R(s)$ be the color of site $+1$ at white tick $2s+1$. The kit defines $\Psi(R)(k)$ as the unique initial color at western depth $k\ge1$ compatible with perpetual alternation. All support statements below concern this one initial row.

## Two finite eastern prefixes determine every western bit

Either of the following prefixes suffices, with arbitrary eastern continuation.

| Eastern sites in order from +1 | Prefix length |
|---|---:|
| Five ones followed by 23 zeros | 28 |
| 111101111 followed by 15 zeros | 24 |

In both cases the kit proves $u_R(s)=s\bmod2$ for every $s$. On black ticks the western neighbor is forced black. On white ticks its color is $1\oplus u_R(s)$. This gives exactly the western neighbor history of phase three of the kit's spatially seven-periodic Rule 30 orbit. Left-permutivity makes the entire reconstructed western half unique. Reading the seven entries of that row gives

$$\Psi(R)(k)=0\quad\Longleftrightarrow\quad k\equiv2\pmod7,\qquad k\ge1.$$

Six of every seven western sites must therefore be black. If the supplied western row is white beyond $W$, the latest possible first failure of the alternating center is the relative tick

$$d(W)=\begin{cases}W+2 & W\equiv1\pmod7,\\ W+1 & \text{otherwise}.\end{cases}$$

Indeed $d(W)$ is the first forced black depth beyond the cutoff. The first disagreement with the reconstructed row causes the first failure of alternation at precisely its depth, by left-permutivity. Truncating the exact western row at $W$ attains the deadline. This uses the official eastern prefix theorems, phase-three ether reconstruction and first-mismatch theorem. [Western support and sharp timing](EtherSupport.lean) · [Eastern locks](https://github.com/WolframInstitute/Rule30PrizeKit/blob/c8d7315957ec96a071e047e0a793c3cdb93acd54/lean/Ruliology/CellularAutomata/Rule30EtherFamilies.lean) · [First-mismatch theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/c8d7315957ec96a071e047e0a793c3cdb93acd54/lean/Ruliology/CellularAutomata/Rule30PeriodTwoSideways.lean)

For the actual singleton at black age $T$ the width bound is $W=T$. Even the finite gate agreement $u_R(s)=s\bmod 2$ on the samples with $2s+2\le d(T)$ suffices. The triangular reconstruction through depth $d(T)$ uses only these samples. The forced black at that depth lies outside the actual row, so alternation fails at or before absolute age $T+d(T)$. Here $u_R$ is computed under the proposed center clock; all these readings can be defined directly from the launch row. [Singleton certificate](SingletonDeadline.lean)

## Why these prefixes cannot cover all finite eastern rows

Start from the all-white eastern half and keep the alternating center drive. The kit proves that from sample 146 onward a black gate sample is followed by two white ones, with the next black exactly three or five samples later. If a restart after any number $n$ of double steps entered either prefix, every odd-indexed gate sample relative to that restart would be black. The samples $n+147$ and $n+149$ would both be black, contradicting the proved gap condition. The all-white east therefore avoids both prefixes at **every** such restart. Its western reconstruction could still have infinite support. The singleton itself has this white eastern half at age zero. Its actual first western bit is white, whereas perpetuating a black-first alternating center requires that bit to be black. The singleton therefore breaks alternation at tick one regardless of how deep the all-white eastern reconstruction goes. [Avoidance proof](EmptyEastBarrier.lean) · [All-white gate theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/c8d7315957ec96a071e047e0a793c3cdb93acd54/lean/Ruliology/CellularAutomata/Rule30GateTrap.lean)

## A finite estimate for other eastern readings

Suppose $u_R$ has period $p>0$ on the inclusive sample interval $[s,s+\ell]$. There is a black at a depth $k$ of the original western reconstruction satisfying

$$1\le k\le2(s+\ell)+3,\qquad 2\ell+4\le 2s+k+4p.$$

To prove this, truncate the reconstructed row at $2(s+\ell)+3$ and let $k$ be its last black. The first site is black, so $k$ exists. The truncated row gives the same west-neighbor readings through tick $2(s+\ell)+2$ by the radius-one light cone. The even ticks are black and the odd readings are the complemented eastern gate. The west-neighbor trace consequently has a $2p$-periodic window from tick $2s$ through $2(s+\ell)+2$. Applying the kit's quantitative Jen bound gives the lower estimate. If the eastern gate is $p$-periodic from $s$ forever, each interval $[D,D+4s+4p]$ contains a black depth of this same initial row. [Finite localization and bounded gaps](LocalizedEast.lean) · [Official quantitative bound](https://github.com/WolframInstitute/Rule30PrizeKit/blob/c8d7315957ec96a071e047e0a793c3cdb93acd54/lean/Ruliology/CellularAutomata/Rule30ZeroBoundary.lean) · [Prior eastern repetition bounds and credits](https://github.com/WolframInstitute/Rule30PrizeKit/blob/c8d7315957ec96a071e047e0a793c3cdb93acd54/lean/Ruliology/CellularAutomata/Rule30GapRepetitions.lean)

## Scope and reproduction

For every finitely supported eastern row $R$, the assertion that $\Psi(R)$ has unbounded support is the official open statement CQ01. Even the all-white eastern case is identified as a milestone. For each singleton onset it suffices to find one reconstructed bit disagreeing with the actual row. To use the finite estimate it would suffice to force an observed window with $2\ell+4>2s+T+4p$. No such window or alternative mismatch has been proved here for all onsets. Excluding alternation for every onset would settle the nonconstant period-two case. The prize also requires every other positive period. [Official coupled question and equivalences](https://github.com/WolframInstitute/Rule30PrizeKit/blob/c8d7315957ec96a071e047e0a793c3cdb93acd54/lean/Ruliology/CellularAutomata/Rule30PeriodTwoCoupled.lean)

David Boyd (Bropdrop) posed the eastern admissibility question. OpenAI Codex developed these consequences and controls from the cited kit results. The exact support formula specializes the kit's ether identification. The quantitative estimates use its existing Jen inequality. No broader historical priority is asserted. The research continues the archived work at commit `1be8097d1fc3e556f336d75e509a437d59b9f74a`.

The partial-claim checker, standalone kernel replay and all-declaration transitive axiom audit were run on the official public head at the time of study and on the preceding study's November 28 kit revision, both using Lean 4.35.0 on one host. From this directory, run

```sh
sha256sum -c SHA256SUMS
bash replay.sh /absolute/path/to/Rule30PrizeKit
```

[Verification records](evidence/)
