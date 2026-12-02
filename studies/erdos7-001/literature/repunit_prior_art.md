# Prior art for arbitrarily sparse odd covers of repunit sequences

Audit date: 2026-12-02. Focus: finite covers of one or finitely many repunit sequences by distinct odd moduli, with arbitrarily small reciprocal sum or union density.

## Direct published result

Michael Filaseta and Wilson Harvey, **Covering subsets of the integers by congruences**, *Acta Arithmetica* 182 (2018), 43–72; published online 2017-12-15; DOI [10.4064/aa161214-4-10](https://doi.org/10.4064/aa161214-4-10).

- Publisher: <https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/182/1/111380/covering-subsets-of-the-integers-by-congruences>
- Journal manuscript, Theorem 3.1, printed page 8: <https://hal.science/hal-04167632v1/document#page=9>. Its primary search index supplied the theorem; live opening encountered an Anubis access denial.
- Author's 2017 thesis, Theorem 3, printed pages 14–17, accessible full proof: <https://sites.oxy.edu/lengyel/originals/papers/hivatkozo/Covering%20Subsets%20of%20the%20Integers%20and%20a%20Result%20on%20Digits%20of%20Fibona%20Harvey%20PhD%20Thesis%20USC.pdf>.
- Original thesis record: <https://scholarcommons.sc.edu/etd/4274/>.

The theorem gives an exact covering of all powers of 2 by finite congruences with distinct moduli, arbitrary lower bounds on every modulus and prime factor, and reciprocal sum below any prescribed positive epsilon. Translation gives the same conclusion for binary repunits. Their construction uses products of pairwise coprime Fermat factors and partitions of exponent classes; a convergent reciprocal-sum tail controls density.

## Extension assessment: our derivation, not a quoted theorem

I did not locate a source explicitly stating the full finite-list-of-even-bases repunit formulation. However, the published construction adapts directly. For even d, put

\[
F_n(d)=d^{2^{n-1}}+1\quad(n\ge1).
\]

These odd factors are pairwise coprime, and the multiplicative order of d modulo F_n(d), or modulo a product whose largest factor index is n, is exactly 2^n. Thus the same exponent-class allocation works. Also gcd(d-1,F_n(d))=1, so the invertible affine map y=(d-1)x+1 converts a cover of d^j into a cover of (d^j-1)/(d-1), preserving moduli. Finally, for finitely many bases, use separated modulus ranges and allocate a fraction of epsilon to each cover. The union's reciprocal sum, and hence its ordinary density, stays below epsilon.

This supports describing the result as an elementary method barrier with close published precedent. It does **not** support a claim of a new phenomenon. The proposed one-period construction using K=12*2^t may provide a different explicit proof, but novelty of that construction was not established by this search.

## Relevance to Erdős #7

Even testing finitely many complete repunit sequences can be compatible with a set of covered integers having arbitrarily small density. Such tests cannot alone certify coverage of all integers. This is a limitation of that testing strategy, not a proof for or against an odd covering system.
