import R031

namespace Rule30Submission.OverlapProfiles
open Ruliology.CellularAutomata Rule30Jen Rule30Diagonals Rule30LeftReset Rule30LeftUnbounded
open Rule30Submission SourceMemory

/-- Two-tick live nonlinear response at depth h+1 of the western cone. -/
def block (h t : Nat) := Scale.response Q 2 t ((h+1:Nat)-(t:Int))

private abbrev B := AncestralProfiles.bond

private theorem product (h t : Nat) : B h t=(D h t && D (h+1) t) := by
  simp only [AncestralProfiles.bond,Q,D,show (h:Int)-t+1=(h+1:Nat)-(t:Int) by omega]

private theorem relation (h t : Nat) : block h t=xor (B (h+2) (t+1))
    (xor (B h t) (xor (B (h+1) t) (B (h+2) t))) := by
  rw [block,NestTransfer.block]
  simp only [L,three,AncestralProfiles.bond,
    show ((h+2:Nat):Int)-(t+1:Nat)=(h+1:Nat)-(t:Int) by omega,
    show ((h+1:Nat):Int)-t-1=h-(t:Int) by omega,
    show ((h+1:Nat):Int)-t+1=(h+2:Nat)-(t:Int) by omega]

private theorem previous (k h : Nat) (obs : EvPer (block h) k)
    (one : EvPer (B (h+1)) k) (two : EvPer (B (h+2)) k) : EvPer (B h) k := by
  obtain ⟨S,c⟩:=obs
  obtain ⟨T,a⟩:=one
  obtain ⟨U,b⟩:=two
  refine ⟨S+T+U,?_⟩
  intro t late
  have e:=c t (by omega)
  rw [relation,relation,show t+k+1=t+1+k by omega,b (t+1) (by omega),
    a t (by omega),b t (by omega)] at e
  exact (by decide : ∀ p v w x y : Bool,xor p (xor x (xor v w))=xor p (xor y (xor v w)) → x=y) _ _ _ _ _ e

private theorem descend (k h n : Nat) (all_ : ∀ j,EvPer (block j) k)
    (a : EvPer (B (h+n)) k) (b : EvPer (B (h+n+1)) k) : EvPer (B h) k := by
  induction n with
  | zero => exact a
  | succ n ih => exact ih (previous _ _ (all_ _) a b) a

/-- Two adjacent zero bond profiles at each deep eventually white cell
    give the boundary conditions to invert the entire live correction westward. -/
theorem no_common (k : Nat) (pos : 0<k) : ¬∀ h,EvPer (block h) k := by
  intro all_
  apply AncestralProfiles.no_common k pos
  intro h
  obtain ⟨j,gt,T,white⟩:=D_infinitely_many_white h
  let n:=j-1-h
  have align : h+n+1=j := by dsimp [n]; omega
  apply descend k h n all_
  · refine ⟨T,fun t ht=>?_⟩
    simp only [product,align,white t ht,white (t+k) (by omega),Bool.and_false]
  · refine ⟨T,fun t ht=>?_⟩
    simp only [product,align,white t ht,white (t+k) (by omega),Bool.false_and]

private theorem small_bond (j K : Nat) (room : j+1≤K) : EvPer (B j) (2^K) := by
  obtain ⟨T,a⟩:=EvPer.of_dvd (D_periodic j) (pow_dvd_pow 2 (show j≤K by omega))
  obtain ⟨S,b⟩:=EvPer.of_dvd (D_periodic (j+1)) (pow_dvd_pow 2 room)
  refine ⟨max T S,fun t ht=>?_⟩
  rw [product,product,a t (by omega),b t (by omega)]

theorem dyadic (h K : Nat) (room : h+3≤K) : EvPer (block h) (2^K) := by
  obtain ⟨T,a⟩:=small_bond h K (by omega)
  obtain ⟨S,b⟩:=small_bond (h+1) K (by omega)
  obtain ⟨U,c⟩:=small_bond (h+2) K (by omega)
  refine ⟨T+S+U,fun t ht=>?_⟩
  rw [relation,relation,show t+2^K+1=t+1+2^K by omega,c (t+1) (by omega),
    c t (by omega),b t (by omega),a t (by omega)]

end Rule30Submission.OverlapProfiles
