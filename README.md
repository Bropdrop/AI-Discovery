# THE WOLFPACK — GOVERNED DISCOVERY.

AI-assisted scientific and mathematical discovery governed by formal verification, adversarial reasoning, cryptographic provenance, human authority and independent review.

**Discover. Challenge. Prove. Preserve. Publish. Repeat.**

## Research for review

**OEIS A186997.** Starting from Paul D. Hanna’s defining equation $A=1+xA^3+x^2A^4$, Lean verifies both exact valuations conjectured by Peter Bala in 2016. If $C_n$ is the $n$th Catalan number, then
$$
v_2(a_{2n+1})=v_2(C_{2n+1})=v_2(C_n)\quad(n\ge0),\qquad
v_2(a_{2n})=3+v_2(C_{n-2})\quad(n\ge2).
$$
The proof also establishes that every coefficient is nonzero. Yildiz’s 2011 theorem already gives the parity pattern. [Lean proof](studies/governed-discovery/lean/A186997Resolution.lean) · [Historical review](studies/governed-discovery/research/a186997.md)

**Structural classification.** For $m,d>1$, a normalized solution of $B=1+xB^d$ modulo $m$ has exactly the base-$d$ repunit support if and only if $m$ is prime and $d$ is a power of $m$. The first $d+1$ coefficients decide the question. At modulus $p^a$, if $r=v_p(d)$, the first nonzero coefficient after degree one occurs at $1+p^{\max(0,r+1-a)}$. [Finite test](studies/governed-discovery/lean/CompositeSupport.lean) · [First witness](studies/governed-discovery/lean/MixedArityGap.lean)

**Two reciprocal theta products.** For every $n\ge1$, $4^n$ divides $\mathrm{A268300}(n)+\mathrm{A268301}(n-1)$. At $n=2$ the sum is $112=7\cdot4^2$, witnessing sharpness. Hanna’s 2022 polynomial triangle A355870 already implies both sequences’ parity laws. [Lean proof](studies/governed-discovery/lean/ThetaIndexDivisibility.lean) · [Priority assessment](studies/governed-discovery/history/public-evidence.md)

The binary classification gives a necessary and sufficient condition for an arbitrary integer series to have odd coefficients exactly at the Mersenne indices. [Criterion and proof](studies/governed-discovery/research/parity.md)

The permanent registry records the exact claim, proof status, historical status, source, and verification evidence. The versioned release candidate includes independently replayable Lean sources, pins, adversarial evidence and file checksums.

[Discovery registry](registry/README.md) · [Versioned research](releases/README.md) · [Reproduction instructions](studies/governed-discovery/REPRODUCE.md) · [Governance](governance/README.md)
