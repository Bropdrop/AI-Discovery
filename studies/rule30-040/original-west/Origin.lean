import Ruliology.CellularAutomata.Rule30Realization
import Ruliology.CellularAutomata.Rule30Prize
import Mathlib.Tactic

namespace Rule30Submission.Origin
open Ruliology.CellularAutomata Rule30Jen Rule30Prize Rule30Realization

/-- Use genuine readings only before T+P. -/
def word (T P n : Nat) : Bool :=
  if n<T then center n else center (T+(n-T)%P)

def root (T P : Nat) : Int → Bool := conf (cell 0) (word T P)

theorem exact_trace (T P n : Nat) : evol (root T P) n 0=word T P n :=
  (realize (cell 0) (word T P)).2 n

theorem measured_prefix (T P n : Nat) (h : n<T+P) : word T P n=center n := by
  by_cases early : n<T
  · simp [word,early]
  · simp only [word,ite_eq_right early,Nat.mod_eq_of_lt (show n-T<P by omega),show T+(n-T)=n by omega]

theorem repeats (T P n : Nat) (h : T≤n) : word T P (n+P)=word T P n := by
  have ready : T≤n+P := by omega
  simp only [word,ite_eq_right (Nat.not_lt.mpr h),ite_eq_right (Nat.not_lt.mpr ready),
    show n+P-T=(n-T)+P by omega,Nat.add_mod_right]

theorem east (T P : Nat) (j : Int) (h : 0<j) : root T P j=false := by
  rw [show root T P j=cell 0 j from (realize _ _).1 j (by omega)]
  simp [cell,show j≠0 by omega]

theorem anchor (T P : Nat) (hp : 0<P) : root T P 0=true := by
  have e := exact_trace T P 0
  exact e.trans ((measured_prefix T P 0 (by omega)).trans (by decide))

/-- All nearer western positions are pinned white by the genuinely measured prefix. -/
theorem near_white (T P d : Nat) (pos : 0<d) (small : d<T+P) : root T P (-(d:Int))=false := by
  let R := cell 0
  have original : conf R center=seed := unique
    (fun p hp => (realize R center).1 p hp)
    (fun n => ((realize R center).2 n).trans (evol_seed n 0).symm)
  have read (f : Nat → Bool) : conf R f (-(d:Int))=lc R f d 0 := by
    simp [conf,show ¬1≤ -(d:Int) by omega]
  have eq := lc_congr R (c:=word T P) (c':=center) d 0 (fun n hn => measured_prefix T P n (by omega))
  change conf R (word T P) (-(d:Int))=false
  rw [read,eq,←read center,original]
  simp [seed,show -(d:Int)≠0 by omega]

end Rule30Submission.Origin
