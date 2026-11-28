# Finite determination of prescribed repunit support

Fix a positive integer modulus $m$, a target radix $d>1$ and any polynomial $P$ over the integers modulo $m$. Its unique pointed series $S=xP(S)$ has exactly the positive $d$-repunits as its support if and only if that equality holds at every index from zero through **$dB+1$**, inclusive. The cutoff $B$ below depends only on $m,d,P$. Coefficients mean their residue classes modulo the full modulus. A target index is one of $1,1+d,1+d+d^2,\ldots$.

The core also gives a smaller one-sided test. Check an arithmetic witness of infinite support, then verify that every nonzero coefficient in degrees $n<B$ is a target index. A theorem for pointed polynomial sources proves that an infinite support contained in the repunits contains all the repunits. [Core theorem](lean/PrescribedSupportPrefix.lean) · [Coefficient-only theorem](optional/PurePrefix.lean)

## Computing the cutoff

For each maximal prime power $q=p^e$ dividing $m$, reduce $P$ modulo $q$, and form the two bivariate polynomials $Q=1-xP(y)$ and $N=y-xy^2P'(y)$. Put $t=p^{e-1}$. Compute total degrees over the actual residue ring and set

$$
 b=\max\bigl(\deg (NQ^{t-1}),\ t\deg Q\bigr),\qquad
 H=q^{(b+1)^2},\qquad B_p=p^{H(d+6)}.
$$

Take $B$ to be the largest $B_p$, with an empty maximum equal to zero when $m=1$. Every quantity is finite. For instance, $P=1+y^2$ modulo two and $d=2$ give $b=3$, $H=65{,}536$ and $B=2^{524288}$. Enumerating this particular bound already exceeds practical resources. The result gives a uniform theorem for all input polynomials, with no claim that the bound is optimal. The constant series, zero slope and modulus one require no exceptions.

## Why a finite prefix suffices

1. A coefficient is nonzero modulo $m$ precisely when it survives modulo at least one maximal prime power $q$. For each such $q$, a base-$p$ digit automaton computes the actual reduced coefficients from the pointed equation. It has at most $H$ states.
2. If $d=p^r$, the target has a base-$p$ automaton with $r+3$ states. A source word outside the target has a representative reaching the same pair of states in length less than $H(r+3)$. If $d$ is foreign to $p$, double the source states to retain canonical positive words. The three-word pumping argument detects an off-target accepted word in length less than $6H$. In either case a discrepancy occurs below $B_p$. The pointed equation gives zero constant term. [Finite source comparison](lean/PrescribedSupportPrefix.lean)
3. If the complete series has finite support, every reduced component does too. A canonical word of length at least the guarded state count can be pumped to give infinitely many distinct positive integers. Thus every finite component is supported below $p^{2H}$, and finite global support ends before $B$. [Prime-power finite cutoff](optional/FiniteSourceCutoff.lean)
4. The first positive repunit greater than $B$ is at most $dB+1$, since every next repunit equals $d$ times its predecessor plus one. Full agreement through $dB+1$ shows both containment and infinitude. The no-holes theorem then gives equality at every index. [Composite coefficient-only decision](optional/PurePrefix.lean)

The arithmetic alternative uses $c$, the least nonnegative representative of $P(0)$. Infinite support is equivalent to the existence of a prime $p$ dividing $m/\gcd(m,c)$ and an integer $0\leq j<\deg P$ such that $p$ does not divide the product of the integer representative of $[y^{j+1}]P$ and $c^j$. This test is finite and independent of the chosen target. [Arithmetic version](lean/PrescribedSupportPrefix.lean)

## Verification

The artifact uses Lean 4.33.1 at commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6 and mathlib at commit 0df444a360eaa60ab8c11dca51a86af692955474. For a fresh replay, first build the Discovery VI dependency modules imported by these three files. In that Lean environment run the commands below. The verification script rebuilds its three modules in a fresh temporary directory, audits the transitive axioms of every theorem they introduce and asks the independent Lean kernel checker to replay each module.

```sh
python3 verify.py
python3 verification/examples.py
```

The examples independently compute 31 coefficients for a prime-field source, a mixed-modulus source, and a finite nonunit-slope source. These bounded checks illustrate the examples. Lean proves the general decision equivalence over all degrees. [Kernel replay](verification/combined-replay.txt) · [Coefficient check output](verification/examples.txt)
