import CounterLift
import Ruliology.CellularAutomata.Rule30Prize

namespace Rule30Submission.IsolatorHidden
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission.Collision Rule30Submission.CounterLift

/-- The same two-emission observable as Observer.signal at position zero. -/
def hidden (v : Row) (t : Nat) := xor (bond v t (-3)) (bond v (t+1) (-2))

private theorem at_origin (v u : Row)
    (same : ∀ x : Int,-3≤x → x≤0 → v x=u x) : hidden v 0=hidden u 0 := by
  have e (n : Nat) (x : Int) (lo : -3≤x-n) (hi : x+n≤0) :
      evol v n x=evol u n x := light v u n x (fun y a b=>same y (by omega) (by omega))
  simp only [hidden,bond,e 0 (-3) (by decide) (by decide),e 0 (-3+1) (by decide) (by decide),
    e 1 (-2) (by decide) (by decide),e 1 (-2+1) (by decide) (by decide)]

/-- Graft an arbitrary infinite center continuation after the verified
    three-step prefix. Reconstruction leaves the four relevant initial cells intact. -/
private theorem graft (u : Row) (f : Nat→Bool) (agree : ∀ t≤3,evol u t 0=f t) :
    (∀ t,evol (conf u f) t 0=f t) ∧ hidden (conf u f) 0=hidden u 0 := by
  refine ⟨(realize u f).2,at_origin _ _ ?_⟩
  intro x lo hi
  have base : conf u (fun t=>evol u t 0)=u :=
    Rule30Realization.unique (realize _ _).1 (realize _ _).2
  rw [←congrFun base x]
  simp only [conf,ite_eq_right (show ¬1≤x by omega)]
  apply lc_congr
  intro t ht
  exact (agree t (by omega)).symm

/-- Jointly preserve this hidden bit and the entire observed finite center prefix. -/
private theorem truncate (v : Row) (C : Nat) :
    ∃ w : Row, Bounded w ∧ (∀ t≤C,evol w t 0=evol v t 0) ∧ hidden w 0=hidden v 0 := by
  let B := C+3
  let w : Row := fun x=>if x < -(B:Int) ∨ (B:Int)<x then false else v x
  have copy (x : Int) (a : -(B:Int)≤x) (b : x≤B) : w x=v x :=
    ite_eq_right (by omega)
  refine ⟨w,⟨B,fun _ h=>ite_eq_left h⟩,?_,?_⟩
  · intro t ht
    apply light
    intro x a b
    apply copy <;> dsimp [B] <;> omega
  · apply at_origin
    intro x a b
    apply copy <;> dsimp [B] <;> omega

/-- Bits are listed from x=−3 toward x=3, least significant first. -/
private def row (k : Nat) (x : Int) : Bool :=
  decide (-3≤x ∧ x≤3) && k.testBit (x+3).toNat

/-- The row 1001101 and the singleton 0001000 have the same center word
    1101 through age three and different two-emission XORs. -/
theorem control : (∀ i : Fin 4, evol (row 89) i 0=cell i 0) ∧
    hidden (row 89) 0=true ∧ hidden seed 0=false := by decide +kernel

/-- One fixed background gives exactly the full actual singleton center trace,
    yet already disagrees on the hidden observable at age zero. For each
    requested finite horizon a bounded witness preserves this disagreement. -/
theorem singleton :
    ∃ v : Row, (∀ t,evol v t 0=cell t 0) ∧ hidden v 0≠hidden seed 0 ∧
      ∀ C, ∃ w : Row, Bounded w ∧ (∀ t≤C,evol w t 0=cell t 0) ∧ hidden w 0≠hidden seed 0 := by
  let v := conf (row 89) (fun t=>cell t 0)
  have g := graft (row 89) (fun t=>cell t 0) (fun t h=>control.1 ⟨t,by omega⟩)
  have dif : hidden v 0≠hidden seed 0 := by
    dsimp only [v]
    rw [g.2,control.2.1,control.2.2]
    decide
  refine ⟨v,g.1,dif,?_⟩
  intro C
  obtain ⟨w,b,matchV,same⟩ := truncate v C
  exact ⟨w,b,fun t h=>(matchV t h).trans (g.1 t),same ▸ dif⟩

-- One seven-cell witness per requested four-bit prefix a b 0 d and hidden
-- value z. Their finite checks are independent of every later center bit.
private def choice (a b d z : Bool) :=
  [0,35,1,20,5,18,37,4,13,63,62,12,56,9,8,57][8*a.toNat+4*b.toNat+2*d.toNat+z.toNat]?.getD 0

private theorem local_table : ∀ a b d z : Bool,
    let u := row (choice a b d z)
    evol u 0 0=a ∧ evol u 1 0=b ∧ evol u 2 0=false ∧ evol u 3 0=d ∧ hidden u 0=z := by
  decide +kernel

/-- A white bit at the third observed age certifies freedom of the hidden bit
    under any prescribed infinite center continuation. -/
theorem white_third (f : Nat→Bool) (white : f 2=false) (z : Bool) :
    ∃ v : Row, (∀ t,evol v t 0=f t) ∧ hidden v 0=z ∧
      ∀ C, ∃ w : Row, Bounded w ∧ (∀ t≤C,evol w t 0=f t) ∧ hidden w 0=z := by
  let u := row (choice (f 0) (f 1) (f 3) z)
  obtain ⟨h0,h1,h2,h3,hb⟩ := local_table (f 0) (f 1) (f 3) z
  have g := graft u f (by
    intro t ht
    interval_cases t
    · exact h0
    · exact h1
    · exact h2.trans white.symm
    · exact h3)
  refine ⟨conf u f,g.1,g.2.trans hb,?_⟩
  intro C
  obtain ⟨w,b,m,same⟩ := truncate (conf u f) C
  exact ⟨w,b,fun t h=>(m t h).trans (g.1 t),same.trans (g.2.trans hb)⟩

/-- These ambiguities occur after arbitrarily late *actual singleton* restarts:
    each witness matches the restarted center for all its future ages.
    The pre-restart history is not prescribed. -/
theorem cofinal (N : Nat) :
    ∃ A≥N, ∀ z : Bool, ∃ v : Row, (∀ t,evol v t 0=cell (A+t) 0) ∧ hidden v 0=z ∧
      ∀ C, ∃ w : Row, Bounded w ∧ (∀ t≤C,evol w t 0=cell (A+t) 0) ∧ hidden w 0=z := by
  have occ : ∃ t≥N+2,cell t 0=false := by
    by_contra! no
    apply Rule30Prize.no_column_eventually_constant 0
    refine ⟨N+2,true,?_⟩
    intro t ht
    cases h : cell t 0 <;> simp_all
  obtain ⟨t,late_,white⟩ := occ
  refine ⟨t-2,by omega,?_⟩
  exact white_third (fun s=>cell (t-2+s) 0) (by simpa only [show t-2+2=t by omega] using white)

end Rule30Submission.IsolatorHidden
