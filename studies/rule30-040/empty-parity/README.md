# Eastern vacancies at successive black center visits

On a black-to-white center transition write $z(t)=1$ when the eastern sites $+1,+2$ are both white, and $w(t)=u(t,-2)$. A single pair of same-phase singleton visits with equal $w$ and different $z$ excludes the proposed period over that interval. This study gives an exact spatial classification of each marked return and a Rule 30 counterexample to the necessity of this observation test. The universal singleton mismatch remains open.

## The finite certificate

Let $c(t)=u(t,0)$. Two applications of $F(l,c,r)=l\mathbin{\oplus}(c\lor r)$, at a tick with $c(t)=1,c(t+1)=0$, give

$$c(t+2)=w(t)\oplus 1\oplus z(t).$$

In particular $w(t)\oplus z(t)$ must be constant on same-phase black-to-white visits in a periodic tail. On an even selection of visits, the XOR of the western bits plus the parity of the count of eastern 00 words equals the XOR of the two-tick center readings. Each launch must be black and its successor white. If the four later readings agree, the table follows directly.

| Eastern words at the four visits | Required western XOR |
|:---|---:|
| 00, 01, 10, 11 | 1 |
| 00, 01, 01, 10 | 1 |
| 00, 00, 00, 11 | 1 |
| 00, 00, 01, 11 | 0 |

An even four-visit western parity and odd eastern count already give a pair with the same western bit and different eastern vacancy. Otherwise $z$ would be a function of the Boolean $w$ on the sampled visits. In an even list with even western parity, each of the two western values occurs an even number of times. Any such function has even XOR there. This extraction also works when the four visits are unevenly spaced. For a pair separated by $nP>0$, disagreement at the two later centers forces a lag-$P$ discrepancy somewhere between them by telescoping the successive comparisons. [Formal parity, extraction and lag witness](EmptyWindows.lean)

| Singleton age | East at +1,+2 | West at −2 | Center two ticks later |
|---:|:---:|---:|---:|
| 39 | 10 | 0 | 1 |
| 53 | 00 | 1 | 1 |
| 67 | 01 | 1 | 0 |
| 81 | 01 | 0 | 1 |

All four visits start black then white. The middle two certify $c(55)\ne c(69)$. This witness excludes period 14 with any proposed onset through age 55. Lean checked the readings against the official singleton using the kit's bit-packed row correctness theorem. [Verified readings](EmptyWindows.lean) · [Official packed-row proof](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5fb591588cfa869bfdc47946799b5ddd70a903d1/lean/Ruliology/CellularAutomata/Rule30Window.lean)

## What an eastern vacancy forces on the preceding black row

Let $A$ be a launch age, $g\ge1$, $B=A+g$, and $x_j=u(A,j)$. Fix an output bit $b$. The following two observations are equivalent for every full-line Rule 30 evolution.

1. The center is black at $A$ and $B$, white at every intervening tick, and the eastern pair at $B$ is 00. The next centers at $B+1,B+2$ are $0,b$.
2. The single older row at $A$ satisfies all five conditions below.

$$
\begin{aligned}
x_{-g-2}&=b, &x_{-g-1}&=(g-1)\bmod 2, &x_{-g}&=0,\\
x_j&=1\quad(-g<j\le g), &&& x_{g+1}\lor x_{g+2}&=1.
\end{aligned}
$$

The outer western bit controls the later center reading. Once the other conditions hold, changing $x_{-g-2}$ changes the two-tick center output while preserving the earlier center history through $B+1$ and the eastern 00 at $B$. For a singleton descendant the older row is fixed by its age. The classification supplies a place to use that restriction. [Two-sided equivalence](MarkedReturn.lean) · [Parameterized finite seeds with both output values](ReturnFront.lean)

### Proof

A run of zero outputs at sites $1,\ldots,n+1$ gives $x_j=x_{j+1}\lor x_{j+2}$ for $0\le j\le n$. Two adjacent equations give $x_j=x_{j+1}$ for $j<n$, since $x_{j+1}=x_{j+2}\lor x_{j+3}$. If the current center is white, a zero output prefix of positive length is therefore equivalent to an input zero prefix one site longer. If the center is black, a zero output prefix of length $n+1$ requires black input at sites $0,\ldots,n$ and a black cell in the terminal pair $n+1,n+2$. These conditions also suffice. Peel the two eastern zeros at $B$ back through the $g-1$ white centers, then through the black center at $A$. This forces the central and eastern black block through $+g$ and the terminal OR. It also proves two consecutive black center visits cannot both carry 00, irrespective of their gap. [Eastern preimage](EmptyPreimage.lean)

Recover the western sites in order of their distance from the center. If the nearest western white is at depth $d\le g$, the solid black interval from $-d+1$ through $d$ produces a black at the center exactly $d$ ticks later, with white center at every intermediate tick. To see this, after one tick there is a black front at $-d+1$ with white sites to its right through $d$. The front advances one position per tick before the right boundary of the blank interval can interfere. A depth $d<g$ would give an earlier black return. If every western site through depth $g$ were black, the whole launch cone $[-g,g]$ would be black, giving a white center after $g$ ticks. Thus depth $g$ is the first western white.

Write $q=x_{-g-1}$, $v=x_{-g-2}$, and $e=x_{g+1}\lor x_{g+2}$. After the first tick the two bits behind the advancing front are $1\oplus q$ and $v\oplus q$, in that order. Each remaining step flips both. The eastern marker $1\oplus e$, originally at $g+1$ after one tick, moves left one site unchanged per step until it reaches site $2$ at $B$. At $B$ the center is black, site $1$ is white, and requiring a white center one tick later fixes $q=(g-1)\bmod2$. The western site $-2$ then equals $v$. The two-tick center is $v\oplus(1\oplus e)$. The eastern vacancy sets $e=1$, so the output is $v$. These computations also prove sufficiency for every $g$, including $g=1$. [Front propagation with both boundaries](ReturnFront.lean)

For the singleton, the terminal OR alone implies $A\ge g+1$, since the row is white strictly east of $A$. This age bound permits recurring fixed gaps at arbitrarily late ages. The official kit already has general bounds on white-run lengths and prior work on moving fronts; historical priority for the marked-return classification is unestablished. [Singleton bound](EmptyPreimage.lean) · [Official center-run bounds](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5fb591588cfa869bfdc47946799b5ddd70a903d1/lean/Ruliology/CellularAutomata/Rule30CenterRuns.lean)

## A nonperiodic center invisible to every test in the question

Construct a target trace with a mandatory black at each $6n$, an additional black at $6n+3$ exactly when $n$ is a square, and whites elsewhere. Its trace is nonperiodic. Sampling at $6n+3$ recovers the squares indicator, whose growing gaps rule out every eventual positive period. Eventual periodicity survives sampling on an arithmetic progression. Every black is followed by two whites, and the distance between successive blacks is at most six.

The official realization theorem supplies one full-line Rule 30 configuration with this exact trace and an all-white initial right half. At every black tick, $c(t+2)=0$, so $w(t)=1\oplus z(t)$. On **every** even selection of black ticks the western XOR equals the eastern vacancy parity. The construction permits an unrestricted left half. It differs from the centered singleton already at the first center update. Thus even a nonperiodic black/white trace with bounded gaps and genuine nonlinear dynamics can evade this particular test forever. The earlier period-ten orbit separately demonstrates evasion on a periodic center. In the additive Rule 150 control the marked-return classification already fails at gap one on a finite seed. [Nonperiodic control](RestrictedObserver.lean) · [Official realization theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5fb591588cfa869bfdc47946799b5ddd70a903d1/lean/Ruliology/CellularAutomata/Rule30Realization.lean) · [Prior periodic control](../recurrence/PeriodTenControl.lean)

## Remaining singleton obligation

For every $P>0,T$, it would suffice to find two singleton ages $a,b\ge T$ with $b-a$ a positive multiple of $P$, both with center readings 10, equal western bits at $-2$, and different eastern vacancy indicators. A parity violation with the opposite orientation, or a different center discrepancy, can also exclude the proposed period. The return classification imposes exact spatial constraints at each mark. No argument here forces incompatible older rows at the same phase for every period and transient. The finite-seed controls and the full-line nonperiodic example explain why enforcing one return equation at a time cannot provide that conclusion without more information about singleton ancestry.

## Verification and provenance

David Boyd (Bropdrop) directed the investigation toward parity on repeated eastern words and overlapping compensation events. OpenAI Codex developed the proofs and controls. The existing research branch and prior archive at `e92a4cf012974fed9d30e67ecabac15363309d56` are retained. The official checker accepted partial claims on two kit checkouts, each with Lean 4.35.0, standalone kernel replay and transitive axiom auditing. Both replays ran on the same host. The verified target list for the prize is empty. [Verification logs](evidence/) · [Previous research](../recurrence/)

From this directory on a machine with the indicated Lean and official kit dependencies available, run

```sh
sha256sum -c SHA256SUMS
bash replay.sh /absolute/path/to/Rule30PrizeKit
```

The script records the kit revision and the hash of the assembled Lean source. For a ZIP-only replay it retrieves the assembly helper by immutable Git commit and checks its SHA-256 before use.
