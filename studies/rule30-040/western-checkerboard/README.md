# A western checkerboard forces a black center run

For every $k,L\ge1$, one spatial observation at any age $a$ suffices. If every even site is black and every odd site white on the inclusive interval

$$
[-9k-L,\,-2k],
$$

then the center is black at **every age from $a+9k$ through $a+9k+L$**. Values outside the interval can be arbitrary. The centered singleton realizes the hypothesis for $a=5144, k=1, L=4$. The general assertion that it realizes such patches for unbounded $L$ remains open in this study. [Proof](Patch.lean) · [Singleton example and controls](Controls.lean)

## How the interval moves

Write `alt` for the configuration with black at even sites. Suppose a row agrees with `alt` on $[l,r]$, ending in black. In one tick, every site in $[l+1,r-1]$ retains its value because all three inputs match the checkerboard. Site $r$ also stays black. Its western neighbor is white, and its own black value makes the Rule 30 OR gate equal to one for either eastern input. After $s$ ticks the interval $[l+s,r]$ therefore still agrees wherever it is nonempty.

If $r-l\ge8$, the site at $r$ is black for nine consecutive ticks. Wolfram's nine-black shield then forces white at $r+1$ and black at $r+2$ at tick nine. The new interval is $[l+9,r+2]$. Its span decreases by seven. Even in the limiting case $r-l=8$, the two new sites give exactly that interval. Iterating $k$ times starting from the displayed interval gives $[-L,0]$ at age $a+9k$. Its black endpoint stays black for another $L$ ticks. [Official nine-black shield](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5fb591588cfa869bfdc47946799b5ddd70a903d1/lean/Ruliology/CellularAutomata/Rule30FiniteBlackRuns.lean#L94-L112)

## Connection to every proposed period

For the singleton, the kit proves that for each $A\ge1$ the center has a white reading in $[A,2A]$. If a black block of $P>0$ ticks begins at age $b$, take $A=b+P$. The later white reading has the same residue modulo $P$ as a black reading in that block. Following this residue class gives a lag-$P$ mismatch at some $b\le t\le2b+P$. [Official white recurrence](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5fb591588cfa869bfdc47946799b5ddd70a903d1/lean/Ruliology/CellularAutomata/Rule30CenterRuns.lean#L135-L146)

Given an arbitrary transient $T$, a patch with $L=T+P$ gives a black block of $P$ ticks beginning at $b=a+9k+T\ge T$. Consequently, unbounded $L$ would imply the exact prize proposition for every $T,P$. The open occurrence question concerns the **excess span** $L=r-l-7k$. Increasing the width while also moving the patch farther from the center may leave this excess bounded. The kit's reverse black-triangle theorem also shows why this criterion asks for substantial new information. A center black run of length $L+10$ already forces the displayed interval at its starting age with $k=1$. Unbounded black runs are a sufficient, stronger target than nonperiodicity. [Official reverse triangle](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5fb591588cfa869bfdc47946799b5ddd70a903d1/lean/Ruliology/CellularAutomata/Rule30CenterRuns.lean#L91-L114)

## Controls and reproduction

At age 5144 the singleton reads `010101010101` at sites $-13$ through $-2$, west to east. The spatial argument forces the five center readings at ages 5153–5157. Lean checks the starting interval against the kit's packed-row correctness theorem. An infinite checkerboard supplies arbitrarily large patches and has a permanently black center, demonstrating why the singleton's recurrent whites matter. For Rule 150, changing only the eastern neighbor of a white-black pair changes the output. The endpoint protection above uses the nonlinear Rule 30 gate. [Controls](Controls.lean)

The reconstruction uses Wolfram kit results for checkerboard parity, the nine-black shield, packed rows and recurrent whites. Research direction and preservation authorization were provided by David Boyd (Bropdrop). OpenAI Codex developed the forward estimate and the accompanying proofs in this study. No claim of historical priority is made.

Run the following with a checkout of either pinned kit revision and its Lean 4.35.0 toolchain.

```sh
./replay.sh /path/to/Rule30PrizeKit
sha256sum -c SHA256SUMS
```

Each run assembles the two local modules, invokes the official partial checker, replays the module with `leanchecker`, and audits the transitive axioms of every local declaration. The two recorded replays used distinct kit checkouts on the same host. The hypothesis of `problem1_of_patches` is open. [Verifier replay](evidence/official-5fb5915.log) · [Second replay](evidence/official-c8d7315.log)
