import OverlapWall
import ReservoirWestern

namespace Rule30Submission.SeedCylinder
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission.OverlapOrbit

/-- At reference site z, only starting sites 1 through 29-z east of the
observed center are prescribed. All farther eastern inputs are arbitrary. -/
def Prefix (row : Int → Bool) (z : Nat) : Prop :=
  ∀ x : Int, 1 ≤ x → (z:Int)+x ≤ 29 → row x = seedRow ((z:Int)+x)

/-- An H+1-tick single-center observation recovers every starting western
site through depth H for each matching eastern cylinder. -/
theorem west_window (v : Int → Bool) (T z H : Nat) (inside : z ≤ 22)
    (prefix_ : Prefix (evol v T) z) (center : ∀ s ≤ H, evol v (T+s) 0 = field s z)
    (d : Nat) (depth : d ≤ H) :
    evol v T (-(d:Int)) = field 0 ((z:Int)-d) := by
  let w (y : Int) := if y ≤ (z:Int) then seedRow y else evol v T (y-z)
  have start : ∀ y ≤ 29, w y = seedRow y := by
    intro y hy
    by_cases h : y ≤ (z:Int)
    · exact ite_eq_left h
    · change (if _ then _ else _) = _
      rw [ite_eq_right h]
      simpa only [show (z:Int)+(y-z)=y by omega] using prefix_ (y-z) (by omega) (by omega)
  have same (s : Nat) (sH : s ≤ H) (x : Int) (x0 : 0 ≤ x) :
      evol v (T+s) x = evol w s ((z:Int)+x) := by
    induction s generalizing x with
    | zero =>
      by_cases h : x=0
      · subst x
        simpa only [Int.add_zero] using (center 0 sH).trans
          (OverlapWall.chamber w start 0 z (by omega)).symm
      · change evol v (T+0) x = w ((z:Int)+x)
        simp only [w,ite_eq_right (by omega : ¬(z:Int)+x≤z),Nat.add_zero,
          show (z:Int)+x-z=x by omega]
    | succ s ih =>
      by_cases h : x=0
      · subst x
        simpa only [Int.add_zero] using (center (s+1) sH).trans
          (OverlapWall.chamber w start (s+1) z (by omega)).symm
      · rw [show T+(s+1)=T+s+1 by omega,evol,evol,ih (by omega) (x-1) (by omega),
            ih (by omega) x x0,ih (by omega) (x+1) (by omega)]
        congr 2 <;> omega
  have wedge (k s : Nat) (ks : k+s ≤ H) (x : Int) (hx : -(k:Int) ≤ x) :
      evol v (T+s) x = evol w s ((z:Int)+x) := by
    induction k generalizing s x with
    | zero => exact same s (by omega) x (by omega)
    | succ k ih =>
      have hu := Rule30FiniteConfigs.evol_left v (T+s) (x+1)
      have hw := Rule30FiniteConfigs.evol_left w s ((z:Int)+(x+1))
      rw [show x+1-1=x by omega] at hu
      rw [show (z:Int)+(x+1)-1=z+x by omega] at hw
      rw [hu,hw,show T+s+1=T+(s+1) by omega,ih (s+1) (by omega) (x+1) (by omega),
        ih s (by omega) (x+1) (by omega),ih s (by omega) (x+1+1) (by omega)]
      congr 3; omega
  have eq := wedge d 0 (by omega) (-(d:Int)) (by omega)
  change evol v (T+0) (-(d:Int)) = w ((z:Int)+ -(d:Int)) at eq
  simpa only [w,ite_eq_left (by omega : (z:Int)+ -(d:Int) ≤ z),Nat.add_zero,sub_eq_add_neg,
    seedRow] using eq

private theorem six_cover : ∀ a : Fin 138, ∃ j : Fin 6,
    field 0 (-((a.val+j.val:Nat):Int)) = true := by decide +kernel

private theorem reference_hit (z B : Nat) (inside : z ≤ 22) :
    ∃ d : Nat, B < d ∧ d ≤ B+6 ∧ field 0 ((z:Int)-d) = true := by
  have back (x : Int) (n : Nat) : field 0 (x-138*(n:Int)) = field 0 x := by
    induction n with
    | zero => simp
    | succ n ih =>
      have eq := spatial 0 (x-138*((n+1:Nat):Int))
      rw [show x-138*((n+1:Nat):Int)+138=x-138*(n:Int) by omega] at eq
      exact eq.symm.trans ih
  let s := B+139-z
  let a : Fin 138 := ⟨s%138,by omega⟩
  obtain ⟨j,hit⟩ := six_cover a
  refine ⟨B+1+j.val,by omega,by omega,?_⟩
  have coord : (z:Int)-((B+1+j.val:Nat):Int) =
      (-((a.val+j.val:Nat):Int)-138*((s/138:Nat):Int))+138 := by
    dsimp [s,a]; omega
  rwa [coord,spatial,back]

/-- Every six consecutive western depths contain a black site at the original
age when the reference center continues. This uses no observed source clock. -/
theorem western_black (v : Int → Bool) (T z : Nat) (inside : z ≤ 22)
    (prefix_ : Prefix (evol v T) z) (center : ∀ s, evol v (T+s) 0 = field s z) (B : Nat) :
    ∃ d : Nat, B < d ∧ d ≤ B+6 ∧ evol v T (-(d:Int)) = true := by
  obtain ⟨d,lo,hi,hit⟩ := reference_hit z B inside
  exact ⟨d,lo,hi,(west_window v T z d inside prefix_ (fun s _ => center s) d (by omega)).trans hit⟩

/-- From a singleton age with this finite eastern prefix, the reference
center word must fail within T+6 further ticks, including both endpoints. -/
theorem singleton_deadline (T z : Nat) (inside : z ≤ 22) (prefix_ : Prefix (cell T) z) :
    ∃ s ≤ T+6, cell (T+s) 0 ≠ field s z := by
  by_contra! agree
  obtain ⟨d,gt,le,hit⟩ := reference_hit z T inside
  have eq := west_window seed T z (T+6) inside (fun x lo hi => by simpa only [evol_seed] using prefix_ x lo hi)
    (by simpa only [evol_seed] using agree) d le
  rw [evol_seed,cell_eq_false_of_lt T (-(d:Int)) (by omega),hit] at eq
  contradiction

/-- At the eastern edge of the chamber this requires only seven initial bits,
0101110 in increasing spatial order. The excluded center clock is 111101110111
in increasing temporal order, beginning at the restart. -/
theorem seven (T : Nat) (starts : ∀ j : Fin 7,
    cell T ((j.val:Int)+1) = (58:Nat).testBit j.val) :
    ∃ s ≤ T+6, cell (T+s) 0 ≠ (3823:Nat).testBit (s%12) := by
  have bits : ∀ j : Fin 7, seedRow (22+((j.val:Int)+1)) = (58:Nat).testBit j.val := by
    decide +kernel
  have match7 : Prefix (cell T) 22 := by
    intro x hx hi
    let j : Fin 7 := ⟨(x-1).toNat,by omega⟩
    have e : (j.val:Int)+1=x := by dsimp [j]; omega
    change cell T x = seedRow (22+x)
    simpa only [e] using (starts j).trans (bits j).symm
  have tab : ∀ a : Fin 12, field a.val 22 = (3823:Nat).testBit (a.val%12) := by decide +kernel
  obtain ⟨s,le,ne⟩ := singleton_deadline T 22 (by decide) match7
  have val : field s 22 = (3823:Nat).testBit (s%12) := by
    simpa only [field,Nat.mod_mod] using tab ⟨s%12,by omega⟩
  exact ⟨s,le,val ▸ ne⟩

end Rule30Submission.SeedCylinder
