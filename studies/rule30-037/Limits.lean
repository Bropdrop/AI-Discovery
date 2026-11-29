import R036

namespace Rule30Submission.TwoSidedMinor
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission

private def trial (n : Nat) := Incoming.flip (RayEther.field 0) ((36*n+1:Nat):Int)
private def fixed (n : Nat) := conf (trial n) Lock.clock

private theorem fixed_clock (n t : Nat) : evol (fixed n) t 0=Lock.clock t :=
  (realize (trial n) Lock.clock).2 t

private theorem before (n t : Nat) (x : Int) (early : x+(t:Int)<36*(n:Int)+1) :
    evol (trial n) t x=RayEther.field t x := by
  rw [←RayEther.history]
  apply CounterLift.light
  exact fun z _ hi=>ite_eq_right (by omega)

private theorem east (n t : Nat) (small : t≤36*n) (x : Int) (pos : 0≤x) :
    evol (fixed n) t x=evol (trial n) t x := by
  induction t generalizing x with
  | zero =>
    by_cases z : x=0
    · subst x
      exact (fixed_clock n 0).trans (before n 0 0 (by omega)).symm
    · exact (realize (trial n) Lock.clock).1 x (by omega)
  | succ t ih =>
    by_cases z : x=0
    · subst x
      exact (fixed_clock n _).trans (before n _ 0 (by omega)).symm
    · rw [evol,evol,ih (by omega) (x-1) (by omega),ih (by omega) x pos,ih (by omega) (x+1) (by omega)]

private def mask (f : Int→Bool) (t : Nat) := evol f t 0 || evol f t 1

-- The first difference from the ether occurs on the selected white phase.
private theorem split (i j : Nat) (ord : i<j) :
    mask (fixed i) (36*i)≠mask (fixed j) (36*i) := by
  let t:=36*i
  let q : Int:=(t+1:Nat)
  have ray:=Incoming.open_ray (RayEther.field 0) q t (fun a _=>by
    rw [RayEther.history]; apply RayEther.white; dsimp [q,t]; omega)
  rw [show q-t=1 by dsimp [q]; omega,RayEther.history] at ray
  have white : Lock.clock t=false := RayEther.white t 0 (by dsimp [t];omega)
  change mask (fixed i) t≠mask (fixed j) t
  simp only [mask,fixed_clock,white,Bool.false_or]
  rw [east i t (by dsimp [t];omega) 1 (by decide),east j t (by dsimp [t];omega) 1 (by decide),
    before j t 1 (by dsimp [t]; omega)]
  exact ray

-- Combine the west of x and the east of y, using their shared center.
private def join (x y : Int→Bool) (p : Int) := if p≤0 then x p else y p

-- If the joined configuration follows the same observable center, the
-- left field is fully driven by that center, and so is the right field.
private theorem constraint (x y : Int→Bool) (c : Nat→Bool) (H : Nat)
    (cx : ∀ t,evol x t 0=c t) (cy : ∀ t,evol y t 0=c t)
    (clock : ∀ t≤H,evol (join x y) t 0=c t) :
    ∀ t<H,mask x t=mask y t := by
  let z:=join x y
  have west (t : Nat) (room : t≤H) (p : Int) (side : p≤0) : evol z t p=evol x t p := by
    induction t generalizing p with
    | zero => exact ite_eq_left side
    | succ t ih =>
      by_cases zero : p=0
      · subst p; exact (clock _ room).trans (cx _).symm
      · rw [evol,evol,ih (by omega) (p-1) (by omega),ih (by omega) p side,ih (by omega) (p+1) (by omega)]
  have east_ (t : Nat) (room : t≤H) (p : Int) (side : 0≤p) : evol z t p=evol y t p := by
    by_cases zero : p=0
    · subst p; exact (clock _ room).trans (cy _).symm
    induction t generalizing p with
    | zero => exact ite_eq_right (by omega)
    | succ t ih =>
      have at_ (q : Int) (right : 0≤q) : evol z t q=evol y t q := by
        by_cases e : q=0
        · subst q; exact (clock _ (by omega)).trans (cy _).symm
        · exact ih (by omega) q right e
      rw [evol,evol,at_ (p-1) (by omega),at_ p side,at_ (p+1) (by omega)]
  intro t small
  have eq := (cx (t+1)).trans (clock (t+1) (by omega)).symm
  change xor (evol x t (-1)) (mask x t)=xor (evol z t (-1)) (evol z t 0||evol z t 1) at eq
  rw [west t (by omega) (-1) (by decide),east_ t (by omega) 0 (by decide),
    east_ t (by omega) 1 (by decide)] at eq
  exact Bool.xor_right_inj.mp eq

/-- Each selected western and eastern word is an actual independent input to
the full-space test. All unmentioned cells are white and the center is shared. -/
def launch (H : Nat) (W E : Fin H→Bool) (x : Int) :=
  if w : -(H:Int)≤x ∧ x<0 then W ⟨(-x-1).toNat,by omega⟩
  else if e : 0<x ∧ x≤H then E ⟨(x-1).toNat,by omega⟩
  else if x=0 then Lock.clock 0 else false

/-- The compatibility table of the same fixed least-period-36 clock has an
identity submatrix of order ceil(H/36)+1 for the exact finite observation
through tick H. Each row and column is a word of H initial input bits.
In particular the rank over every field is at least this order. -/
theorem identity_minor (H : Nat) :
    let K:=(H+35)/36+1
    ∃ W E : Fin K→Fin H→Bool, ∀ i j : Fin K,
      (∀ t≤H,evol (launch H (W i) (E j)) t 0=Lock.clock t) ↔ i=j := by
  let K:=(H+35)/36+1
  let W (i : Fin K) (a : Fin H) := fixed i.val (-((a.val:Int)+1))
  let E (j : Fin K) (a : Fin H) := fixed j.val ((a.val:Int)+1)
  refine ⟨W,E,?_⟩
  intro i j
  let z:=join (fixed i.val) (fixed j.val)
  have local_ (t : Nat) (room : t≤H) : evol (launch H (W i) (E j)) t 0=evol z t 0 := by
    apply CounterLift.light
    intro x lo hi
    by_cases negative : x<0
    · simp only [launch,dite_eq_left (by omega : -(H:Int)≤x ∧ x<0),W,z,join,
        ite_eq_left (by omega : x≤0),show -(((-x-1).toNat:Int)+1)=x by omega]
    by_cases positive : 0<x
    · simp only [launch,dite_eq_right (by omega : ¬(-(H:Int)≤x ∧ x<0)),
        dite_eq_left (by omega : 0<x ∧ x≤H),E,z,join,ite_eq_right (by omega : ¬x≤0),
        show ((x-1).toNat:Int)+1=x by omega]
    · have zero : x=0 := by omega
      subst x
      simp only [launch,not_lt_of_ge le_rfl,and_false,false_and,dite_false,ite_true,z,join,ite_eq_left le_rfl]
      exact (fixed_clock i.val 0).symm
  constructor
  · intro seen
    have same:=constraint (fixed i.val) (fixed j.val) Lock.clock H (fixed_clock _) (fixed_clock _)
      (fun t ht=>(local_ t ht).symm.trans (seen t ht))
    by_contra different
    have ne : i.val≠j.val := fun e=>different (Fin.ext e)
    rcases lt_or_gt_of_ne ne with lt|gt
    · have cap:=j.isLt
      exact split i.val j.val lt (same _ (by change _<(H+35)/36+1 at cap; omega))
    · have cap:=i.isLt
      exact split j.val i.val gt (same _ (by change _<(H+35)/36+1 at cap; omega)).symm
  · rintro rfl t ht
    have equal : z=fixed i.val := by funext x; simp only [z,join,ite_self]
    rw [local_ t ht,equal,fixed_clock]

end Rule30Submission.TwoSidedMinor
