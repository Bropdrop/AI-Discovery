import Strip
import TileCore
import Qualified

namespace Rule30Submission.StripCore
open Ruliology.CellularAutomata Rule30Jen
open Rule30Submission.Sieve Rule30Submission.TileCore Rule30Submission.TileBoundary
open Rule30Submission.TileTransfer Rule30Submission.MovingEval Rule30Submission.Scale

/-- Base for either orientation. In both cases the physically inward coordinate is n=d−|x|. -/
def base (east : Bool) (d : Nat) : Int := if east then (d:Int) else -(d:Int)

private theorem bounds (r D K H S a b : Nat) (a_in : a<2*K) (b_in : S≤b)
    (b_end : b<S+H) (forward : 2*K≤S) (backward : S+H+2*K≤D)
    (u : Site) (mem : within (2^r) (D-2*K+a,b) u) :
    u.1<2^r*D ∧ 2^r*D-u.1≤u.2 ∧ u.2<u.1 := by
  let p := 2^r
  change p*(D-2*K+a)≤u.1 ∧ u.1<p*(D-2*K+a)+p ∧ p*b≤u.2 ∧ u.2<p*b+p at mem
  change u.1<p*D ∧ p*D-u.1≤u.2 ∧ u.2<u.1
  have a_hi : D-2*K+a+1≤D := by omega
  have b_hi : b+1≤D-2*K := by omega
  have d_split : p*D=p*(D-2*K)+p*(2*K) := by
    rw [←Nat.mul_add]; congr 1; omega
  have c0 := Nat.mul_le_mul_left p a_hi
  have c1 := Nat.mul_le_mul_left p b_hi
  have c2 := Nat.mul_le_mul_left p (show D-2*K≤D-2*K+a by omega)
  have c3 := Nat.mul_le_mul_left p (show 2*K≤b by omega)
  rw [Nat.mul_succ] at c0 c1
  omega

/-- Every fine site is strictly on the chosen side, in both causal cones,
    and has exactly its original Sieve depth. No center site is duplicated. -/
theorem inside (east : Bool) (r D K H S a b : Nat)
    (a_in : a<2*K) (b_in : S≤b) (b_end : b<S+H) (forward : 2*K≤S)
    (backward : S+H+2*K≤D) (u : Site) (mem : within (2^r) (D-2*K+a,b) u) :
    let d := 2^r*D
    let x := pos east (base east d) u.1
    (if east then 0<x else x<0) ∧ x.natAbs≤u.2 ∧
      x.natAbs+u.2<d ∧ d-x.natAbs=u.1 := by
  have h := bounds r D K H S a b a_in b_in b_end forward backward u mem
  cases east <;> simp only [base,pos,Bool.false_eq_true,ite_false,ite_true] <;> omega

/-- On this patch the first state lane equals the actual response coefficient
    of a unit emission at the represented space/time point. -/
theorem impulse_weight (east : Bool) (A r D K H S a b : Nat)
    (a_in : a<2*K) (b_in : S≤b) (b_end : b<S+H) (forward : 2*K≤S)
    (backward : S+H+2*K≤D) (u : Site) (mem : within (2^r) (D-2*K+a,b) u) :
    let d := 2^r*D
    let x := pos east (base east d) u.1
    bit (response (NestSlice.pulse (A+u.2) x) d A 0)=(state u).1 := by
  have h := inside east r D K H S a b a_in b_in b_end forward backward u mem
  dsimp only at h ⊢
  rw [Sieve.impulse _ _ _ _ (by omega),h.2.2.2]

theorem same_tile (east : Bool) (A r D K H S a b : Nat)
    (a_in : a<2*K) (b_in : S≤b) (b_end : b<S+H) (forward : 2*K≤S)
    (backward : S+H+2*K≤D) :
    let c := base east (2^r*D)
    let n := D-2*K+a
    tile (masked A east c) r (n,b)=tile (genuine A east c) r (n,b) := by
  let p := 2^r
  let n := D-2*K+a
  have pp : 0<p := Nat.two_pow_pos r
  have cone (x : Nat) (lo : p*n≤x) (hi : x<p*n+p) :
      |pos east (base east (p*D)) (x:Int)|≤(p*b:Nat) := by
    have mem : within p (n,b) (x,p*b) := by
      change p*n≤x ∧ x<p*n+p ∧ p*b≤p*b ∧ p*b<p*b+p
      exact ⟨lo,hi,Nat.le_refl _,by omega⟩
    have e := (inside east r D K H S a b a_in b_in b_end forward backward (x,p*b) mem).2.1
    change (pos east (base east (p*D)) (x:Int)).natAbs≤p*b at e
    simpa only [Int.natCast_natAbs] using (Nat.cast_le (α:=Int)).mpr e
  dsimp only
  rw [actual_interior _ _ _ _ _ _ (cone (p*n) (by omega) (by omega)),actual]
  have h := cone (p*n+p-1) (by omega) (by omega)
  change |pos east (base east (p*D)) ((p*n:Nat)+(p:Int)-1)|≤(p*b:Nat)
  rw [show ((p*n:Nat):Int)+(p:Int)-1=((p*n+p-1:Nat):Int) by omega]
  exact h

/-- The same checkerboard readout is obtained from all genuine bonds or
    from their restart-cone mask. Its coordinates also pass the backward cutoff. -/
theorem masked_patch (east : Bool) (A r D K H S : Nat)
    (forward : 2*K≤S) (backward : S+H+2*K≤D) :
    let c := base east (2^r*D)
    Strip.patch (masked A east c) r K H (D-2*K) S =
      Strip.patch (genuine A east c) r K H (D-2*K) S := by
  dsimp only
  unfold Strip.patch
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  have il := Finset.mem_range.mp hi
  have jl := Finset.mem_range.mp hj
  have z (a : Nat) (h : a<2*K) :=
    same_tile east A r D K H S a (S+i) h (by omega) (by omega) forward backward
  unfold Strip.face
  rw [z (2*j) (by omega),show D-2*K+2*j+1=D-2*K+(2*j+1) by omega,z (2*j+1) (by omega)]

/-- After the desired patch geometry has been prescribed, the odd cofactor can
    be enlarged once and held fixed. All later dyadic widths still meet the
    original period-dependent condition on the full physical core. -/
theorem qualifying (P K H S : Nat) (hp : 0<P) :
    ∃ v m : Nat, Odd m ∧ S+H+2*K≤3*m ∧ 256∣2^v*m ∧ ∀ r : Nat,
      let d := 2^(v+r)*(3*m)
      2^r≤d ∧ ∀ T, T≤18+d → (∀ t≥T, cell (t+P) 0=cell t 0) →
        response (Interior.core (18+d)) d (18+d) 0=Joined.seam (d-2) (18+d) := by
  obtain ⟨J,jpos,jphase,need⟩ := Qualified.required_core P hp
  obtain ⟨v,a,odd,fac⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : J≠0)
  let B := S+H+2*K
  let b := 2*B+1
  let m := a*b
  have a_pos : 0<a := by obtain ⟨s,hs⟩ := odd; omega
  have b_pos : 0<b := by dsimp [b]; omega
  have m_pos : 0<m := Nat.mul_pos a_pos b_pos
  have b_odd : Odd b := ⟨B,rfl⟩
  have phase : 256∣2^v*m := by
    rw [show 2^v*m=J*b by rw [fac]; dsimp [m]; ring]
    exact dvd_trans jphase (dvd_mul_right J b)
  have big : b≤m := Nat.le_mul_of_pos_left _ a_pos
  refine ⟨v,m,odd.mul b_odd,?_,phase,?_⟩
  · change B≤3*m
    dsimp [b] at big; omega
  · intro r
    dsimp only
    let d := 2^(v+r)*(3*m)
    have adm : J∣d := by
      refine ⟨2^r*(3*b),?_⟩
      dsimp [d,m]; rw [fac,pow_add]; ring
    have grow : 2^r≤d := by
      have h := Nat.le_mul_of_pos_left (2^r) (Nat.two_pow_pos v)
      have g := Nat.le_mul_of_pos_right (2^v*2^r) (by omega : 0<3*m)
      dsimp [d]; rw [pow_add]; omega
    have wide : 256≤d := Nat.le_of_dvd ((Nat.two_pow_pos r).trans_le grow) (dvd_trans jphase adm)
    exact ⟨grow,need d wide adm⟩

end Rule30Submission.StripCore
