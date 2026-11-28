import PrimeSupportWitness
import SourceRepunitClassification

/-! No proper infinite subset of the positive repunits is the support
of a modular pointed polynomial source, for arbitrary degree and slope. -/
namespace GovernedDiscovery.CompositeRepunitNoHoles
open PowerSeries GeneralizedParity SparseTail

/-- Unbounded thin support is the entire repunit set. A surviving prime p
already sees every repunit in the original source, with explicit amplitudes
c·((b_d mod p)c^(d−1))^k. The prime divides the effective modulus and is
coprime to the actual slope. -/
theorem full_support_and_residues (m c d : ℕ) (hm : 0<m) (hd : 1<d)
    (P : Polynomial (ZMod m)) (hc : P.coeff 0=(c : ZMod m))
    (S : PowerSeries (ZMod m)) (src : S=X*P.eval₂ C S) (thin : Thin d S) (unb : Unbounded S) :
    (∀ n, coeff n S≠0 ↔ ∃ k, n=repunitIndex d (k+1)) ∧
    ∃ p, p.Prime ∧ p∣m/m.gcd c ∧ ¬p∣c ∧ (∃ r, d=p^r) ∧
      let b : ZMod p:=(((P.coeff d).val*c^(d-1) : ℕ):ZMod p)
      b≠0 ∧ ∀ k, ((coeff (repunitIndex d (k+1)) S).val : ZMod p)=(c : ZMod p)*b^k := by
  obtain ⟨p,pr,pq,B,U,b0,us,ub,incl,shape,scale⟩:=
    PrimeSupportWitness.exists_prime_witness m c hm P hc S src unb
  let : Fact p.Prime:=⟨pr⟩
  have ut : Thin d U := fun n nz => thin n (incl n nz)
  obtain ⟨radix,_,top,_⟩:=(SourceRepunitClassification.unbounded_thin_iff hd B U us).mp ⟨ut,ub⟩
  have fieldResult :
      (∀ n, coeff n U≠0 ↔ ∃ k, n=repunitIndex d (k+1)) ∧
      ∀ k, coeff (repunitIndex d (k+1)) U=B.coeff 0*(B.coeff d)^k := by
    obtain ⟨r,rfl⟩:=radix
    exact PrimeRepunitRigidity.no_holes_and_values p r hd B U us ut ub
  have bd:=shape (d-1)
  rw [show d-1+1=d by omega] at bd
  have notdiv : ¬p∣c := by
    intro div
    have z: (c : ZMod p)=0 := (ZMod.natCast_eq_zero_iff ..).mpr div
    apply top
    rw [bd,Nat.cast_mul,Nat.cast_pow,z,zero_pow (by omega : d-1≠0),mul_zero]
  refine ⟨fun n => ⟨thin n,fun mbr => incl n ((fieldResult.1 n).mpr mbr)⟩,
    p,pr,pq,notdiv,radix,?_,?_⟩
  · exact bd ▸ top
  · intro k
    rw [scale,fieldResult.2 k,b0,one_mul,bd]

/-- The result also characterizes all unbounded thin source solutions as
those whose support is exactly the full positive-repunit set. -/
theorem thin_unbounded_iff_exact (m c d : ℕ) (hm : 0<m) (hd : 1<d)
    (P : Polynomial (ZMod m)) (hc : P.coeff 0=(c : ZMod m))
    (S : PowerSeries (ZMod m)) (src : S=X*P.eval₂ C S) :
    Thin d S ∧ Unbounded S ↔ ∀ n, coeff n S≠0 ↔ ∃ k,n=repunitIndex d (k+1) := by
  constructor
  · rintro ⟨thin,unb⟩
    exact (full_support_and_residues m c d hm hd P hc S src thin unb).1
  · intro exactSupport
    exact ⟨fun n => (exactSupport n).mp,unbounded_of_exact hd exactSupport⟩

#print axioms full_support_and_residues
#print axioms thin_unbounded_iff_exact
end GovernedDiscovery.CompositeRepunitNoHoles
