import Origin
import Ruliology.CellularAutomata.Rule30LightCone
import Ruliology.CellularAutomata.Rule30FiniteBlackRuns

namespace Rule30Submission.RootGap
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission.Origin

/-- A finite return of the prescribed center and its mask forces another
black in the *original* row, no farther than 2B beyond any black at depth k. -/
theorem finite_return (x : Int → Bool) (A B k : Nat) (hAB : A<B)
    (black : x (-(k:Int))=true)
    (centers : ∀ s≤k+B, evol x (A+s) 0=evol x (B+s) 0)
    (masks : ∀ s<k+B, Rule30FiniteMaskedJen.orCol x 0 (A+s)=Rule30FiniteMaskedJen.orCol x 0 (B+s)) :
    ∃ d : Nat, k<d ∧ d≤k+2*B ∧ x (-(d:Int))=true := by
  by_contra absent
  let y (p : Int) := if p < -(k:Int) then false else x p
  have left (p : Int) (h : p < -(k:Int)) : y p=false := by simp [y,h]
  have anchor : y (-(k:Int))=true := by simpa [y] using black
  let p : Int := -(k:Int)-(B:Int)
  have agrees (n : Nat) (hn : n≤B) : evol x n p=evol y n p := by
    apply Rule30LightCone.evol_window
    intro q hq _
    by_cases h : q < -(k:Int)
    · rw [left q h]
      apply Bool.eq_false_of_not_eq_true
      intro on
      have neg : -(((-q).toNat:Int))=q := by omega
      exact absent ⟨(-q).toNat,by omega,by dsimp [p] at hq;omega,by rwa [neg]⟩
    · simp [y,h]
  have same := (Rule30FiniteMaskedJen.determine x (i:=0) (k+B) centers masks (k+B) 0 (by omega)).1
  have pos : (0:Int)-((k+B:Nat):Int)=p := by dsimp [p];omega
  simp only [Nat.add_zero,pos] at same
  rw [agrees A (by omega),agrees B (by omega),
    Rule30FiniteConfigs.evol_eq_false_of_lt left A p (by dsimp [p];omega)] at same
  have on := Rule30FiniteConfigs.evol_left_edge anchor left B
  exact Bool.false_ne_true (same.trans on)

/-- Every interval of 2B western depths contains an originally black site
when the joint return from A to B continues forever. -/
theorem bounded_gaps (x : Int → Bool) (A B : Nat) (hAB : A<B) (black : x 0=true)
    (centers : ∀ s, evol x (A+s) 0=evol x (B+s) 0)
    (masks : ∀ s, Rule30FiniteMaskedJen.orCol x 0 (A+s)=Rule30FiniteMaskedJen.orCol x 0 (B+s)) :
    ∀ K : Nat, ∃ d : Nat, K<d ∧ d≤K+2*B ∧ x (-(d:Int))=true := by
  have next (k : Nat) (h : x (-(k:Int))=true) :=
    finite_return x A B k hAB h (fun s _ => centers s) (fun s _ => masks s)
  intro K
  induction K with
  | zero => exact next 0 (by simpa using black)
  | succ n ih =>
    obtain ⟨d,lo,hi,on⟩ := ih
    by_cases far : n+1<d
    · exact ⟨d,far,by omega,on⟩
    · have eq : d=n+1 := by omega
      exact next (n+1) (eq ▸ on)

/-- A finite test on one copy in the cyclic extension of the measured word.
Every white phase lies in a white run immediately following nine black cells.
An all-black word satisfies the test vacuously. -/
def WhiteRuns (T P : Nat) : Prop :=
  ∀ r<P, word T P (T+P+9+r)=false →
    ∃ b j : Nat, T≤b ∧ b+9+j=T+P+9+r ∧
      (∀ i<9, word T P (b+i)=true) ∧ (∀ i≤j, word T P (b+9+i)=false)

private theorem lap (T P u m : Nat) (h : T≤u) : word T P (u+m*P)=word T P u := by
  simp only [word,ite_eq_right (show ¬u+m*P<T by omega),ite_eq_right (Nat.not_lt.mpr h),
    show u+m*P-T=u-T+m*P by omega,Nat.add_mul_mod_self_right]

/-- Independent of all genuine center readings at and beyond T+P. -/
theorem shielded_root (T P : Nat) (hp : 0<P) (cover : WhiteRuns T P) (K : Nat) :
    ∃ d : Nat, K<d ∧ d≤K+2*(T+2*P+9) ∧ root T P (-(d:Int))=true := by
  let A := T+P+9
  let x := root T P
  have bits (n : Nat) : evol x n 0=word T P n := exact_trace T P n
  have cen (s : Nat) : evol x (A+s) 0=evol x (A+P+s) 0 := by
    rw [bits,bits,show A+P+s=A+s+P by omega,repeats T P _ (by dsimp [A];omega)]
  have mask (s : Nat) : Rule30FiniteMaskedJen.orCol x 0 (A+s)=Rule30FiniteMaskedJen.orCol x 0 (A+P+s) := by
    unfold Rule30FiniteMaskedJen.orCol
    rw [show (0:Int)+1=1 by decide,←cen s,bits]
    cases col : word T P (A+s) with
    | true => rfl
    | false =>
      simp only [Bool.false_or]
      let m := s/P
      let r := s%P
      have decomp : r+m*P=s := by simpa only [m,r,Nat.mul_comm (s/P) P] using Nat.mod_add_div s P
      have pale : word T P (A+r)=false := by
        rw [show A+s=A+r+m*P by omega,lap T P _ _ (by dsimp [A];omega)] at col
        exact col
      obtain ⟨b,j,launch,offset,dark,white⟩ := cover r (Nat.mod_lt _ hp) pale
      have rhs (m' : Nat) : evol x (b+9+j+m'*P) 1=decide (j≠0) := by
        have d (i : Nat) (hi : i<9) : evol x (b+m'*P+i) 0=true := by
          rw [bits,show b+m'*P+i=b+i+m'*P by omega,lap T P _ _ (by omega),dark _ hi]
        have w (i : Nat) (hi : i≤j) : evol x (b+m'*P+9+i) 0=false := by
          rw [bits,show b+m'*P+9+i=b+9+i+m'*P by omega,lap T P _ _ (by omega),white _ hi]
        have v := (Rule30FiniteBlackRuns.col_in_white_run' x 0 j (b+m'*P) d w).1
        simpa only [show b+m'*P+9+j=b+9+j+m'*P by omega,Int.zero_add] using v
      change b+9+j=A+r at offset
      rw [show A+s=b+9+j+m*P by omega,show A+P+s=b+9+j+(m+1)*P by rw [Nat.succ_mul];omega,rhs,rhs]
  have h := bounded_gaps x A (A+P) (by omega) (anchor T P hp) cen mask K
  simpa only [show A+P=T+2*P+9 by dsimp [A];omega] using h

/-- A black root cell in the first admissible range, without hypothesizing
any genuine future mismatch. -/
theorem forbidden_site (T P : Nat) (hp : 0<P) (cover : WhiteRuns T P) :
    ∃ d : Nat, T+P≤d ∧ d≤2*(T+2*P+9) ∧ root T P (-(d:Int))=true := by
  obtain ⟨d,pos,hi,on⟩ := shielded_root T P hp cover 0
  have lo : T+P≤d := by
    by_contra h
    rw [near_white T P d pos (by omega)] at on
    contradiction
  exact ⟨d,lo,by omega,on⟩

end Rule30Submission.RootGap
