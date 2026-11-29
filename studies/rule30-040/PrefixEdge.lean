import EasternRay
import Ruliology.CellularAutomata.Rule30Diagonals

namespace Rule30Submission.PrefixEdge
open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30Diagonals

private theorem jump (j A t : Nat) (h : 2^j ∣ A) : R j (t+A)=R j t := by
  obtain ⟨m,hm⟩:=h
  simpa only [hm,Nat.mul_comm (2^j)] using periodic_mul (T:=0) (f:=R j) (fun s _=>R_periodic j s) m t (by omega)

/-- Two shallow eastern edge clocks distinguish three of the four phases
of an incoming ray that misses the outermost black site. -/
private theorem odd_phase (A : Nat) (one : R 1 A=false) (three : R 3 (A+1)=false) : A%4=0 := by
  let i : Fin 8:=⟨A%8,Nat.mod_lt _ (by decide)⟩
  have e : A=i.val+8*(A/8) := (Nat.mod_add_div _ _).symm
  have first:=jump 1 (8*(A/8)) i.val (dvd_mul_of_dvd_left (by decide : 2^1∣8) _)
  have second:=jump 3 (8*(A/8)) (i.val+1) (dvd_mul_of_dvd_left (by decide : 2^3∣8) _)
  rw [←e] at first
  rw [show i.val+1+8*(A/8)=A+1 by omega] at second
  have finite_ : ∀ z : Fin 8,R 1 z.val=false → R 3 (z.val+1)=false → z.val%4=0 := by decide +kernel
  have got:=finite_ i (first.symm.trans one) (second.symm.trans three)
  dsimp [i] at got; omega

/-- A fully open physical incoming gate ray that starts at or beyond the
right edge of the singleton can have only absolute ray index 7 modulo 8. -/
theorem residue (a h : Nat) (outside : a≤h)
    (white : ∀s≤h,cell (a+s) ((h-s:Nat):Int)=false) : (a+h)%8=7 := by
  let b:=h-a
  by_cases even_ : b%2=0
  · let j:=b/2
    have eq : a+j=h-j := by dsimp [j,b] at *;omega
    have edge:=R_zero (a+j)
    change cell (a+j) (((a+j:Nat):Int)-0)=true at edge
    simp only [Int.sub_zero] at edge
    have gate:=white j (by dsimp [j,b];omega)
    rw [←eq,edge] at gate;contradiction
  · let j:=b/2+1
    let A:=a+j
    have eq1 : ((h-j:Nat):Int)=(A:Int)-1 := by dsimp [A,j,b] at *;omega
    have one : R 1 A=false := by
      change cell (a+j) ((A:Int)-1)=false
      rw [←eq1];exact white j (by dsimp [j,b] at *;omega)
    have ahead : j+1≤h := by
      by_contra! too
      have eq:A=1:=by dsimp [A,j,b] at *;omega
      rw [eq] at one;exact (by decide : R 1 1≠false) one
    have three : R 3 (A+1)=false := by
      change cell (A+1) (((A+1:Nat):Int)-3)=false
      rw [show A+1=a+(j+1) by dsimp [A];omega,show (((a+(j+1):Nat):Int)-3)=((h-(j+1):Nat):Int) by dsimp [j,b] at *;omega]
      exact white _ ahead
    have shape:=odd_phase A one three
    dsimp [A,j,b] at shape even_ ⊢;omega

private theorem evolve_from (a t : Nat) (p : Int) : evol (cell a) t p=cell (a+t) p := by
  induction t generalizing p with
  | zero => simp [evol]
  | succ t ih => rw [show a+(t+1)=a+t+1 by omega,evol,cell,ih,ih,ih]

/-- Every balanced fork with the genuine singleton row on one side must
satisfy the arithmetic exclusion; the second row can be arbitrary. -/
theorem balanced (a h : Nat) (y : Int→Bool) (outside : a≤h)
    (west : Timing.westAt (cell a) y 0 0 (h+1))
    (east : EasternFront.First (EasternRay.half (cell a) 0) (EasternRay.half y 0) 0 (h+1))
    (clock : ∀s≤h+1,cell (a+s) 0=evol y s 0) : (a+h)%8=7 := by
  have common (s : Nat) (hs : s≤h+1) : evol (cell a) s 0=evol y s 0 := (evolve_from _ _ _).trans (clock _ hs)
  have ray:=(EasternRay.balanced _ _ _ _ west east (fun t ht=>common t (by omega))).mp (common _ le_rfl)
  exact residue a h outside (fun s hs=>by simpa only [evolve_from,Int.zero_add] using ray s hs)

/-- A bounded attempt to obstruct the missed crossing fails at arbitrarily
late ages in the actual singleton. Every gate in the first L odd edge layers
visited by this ray vanishes, at all indicated dyadic translates. -/
theorem odd_collar (A L : Nat) (phase : 2^(2*L)∣A) (i : Nat) (lt : i<L) :
    cell (A+i) ((A:Int)-1-i)=false := by
  let j:=1+2*i
  have dvd : 2^j∣A := dvd_trans (pow_dvd_pow (2:Nat) (show j≤2*L by dsimp [j];omega)) phase
  have eq:=jump j A i dvd
  change cell (i+A) (((i+A:Nat):Int)-j)=cell i ((i:Int)-j) at eq
  rw [show i+A=A+i by omega,show (((A+i:Nat):Int)-j)=(A:Int)-1-i by dsimp [j];omega] at eq
  exact eq.trans (cell_eq_false_of_lt i _ (by dsimp [j];omega))

/-- A full center-reaching open ray really occurs at absolute index 7.
This is a ray control; it supplies no pair of recurrent singleton histories. -/
theorem seven : ∀s : Fin 8, cell s.val ((7-s.val:Nat):Int)=false := by decide +kernel

end Rule30Submission.PrefixEdge
