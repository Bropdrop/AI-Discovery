import Ruliology.CellularAutomata.Rule30Realization
import Mathlib.Tactic

namespace Rule30Submission.PeriodTenControl
open Ruliology.CellularAutomata Rule30Jen Rule30Realization

/-- One torus tile, of spatial width 155 and temporal height 10. -/
private def rows : List Nat :=
  [30465483876396857963954322099272582410945933683,
   30398957673815549451195930114455634888267701020,
   30640366682132924215088273309238979682048797095,
   30063096850559149356979728948225418398440500920,
   31003362430561402452521414845389209582046241421,
   29331576786089335827282397141406186972798596820,
   34018046463971801262056909463909989507282489943,
   23307593389313449281879823414351458995755311056,
   35457757208718011413405315690284315749817696345,
   19001079419067814718822559829098036953246490830]
private def bit (t x : Nat) := (rows.getD t 0).testBit x
def field (t : Nat) (x : Int) := bit (t%10) (x%155).toNat

set_option maxRecDepth 10000 in
private theorem tile : ∀ t : Fin 10, ∀ j : Fin 155,
    bit ((t.val+1)%10) j.val=rule (bit t.val ((j.val+154)%155))
      (bit t.val j.val) (bit t.val ((j.val+1)%155)) := by decide +kernel

theorem orbit (t : Nat) (x : Int) : evol (field 0) t x=field t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [evol,ih,ih,ih]
    have eq:=tile ⟨t%10,by omega⟩ ⟨(x%155).toNat,by omega⟩
    simpa only [field,show (t%10+1)%10=(t+1)%10 by omega,
      show ((x%155).toNat+154)%155=((x-1)%155).toNat by omega,
      show ((x%155).toNat+1)%155=((x+1)%155).toNat by omega] using eq.symm

/-- Black at even phases, white at odd phases, forever. -/
theorem alternating (t : Nat) : field t 0=decide (t%2=0) := by
  have K : ∀j : Fin 10,bit j.val 0=decide (j.val%2=0) := by decide +kernel
  simpa only [field,show (0:Int)%155=0 by decide,Int.toNat_zero,
    show t%10%2=t%2 by omega] using K ⟨t%10,by omega⟩

def east (t : Nat) : Bool × Bool := (field t 1,field t 2)
def west (t : Nat) := xor (xor (field t (-2)) (field (t+2) (-2)))
                            (xor (field (t+4) (-2)) (field (t+6) (-2)))

/-- In ONE orbit, the full square occurs and the very next four-visit
window has even western parity. These adjacent witnesses recur arbitrarily
late, and the center comparison at lag two is always silent. -/
theorem consecutive (a : Nat) (phase : a%10=8) :
    [east a,east (a+2),east (a+4),east (a+6)] =
      [(false,false),(true,false),(true,true),(false,true)] ∧
    west a=true ∧ west (a+2)=false ∧
    [east (a+2),east (a+4),east (a+6),east (a+8)] =
      [(true,false),(true,true),(false,true),(true,true)] ∧
    ∀s,field (a+s) 0=field (a+2+s) 0 := by
  have base : ∀j : Fin 10,∀ x : Int,field (a+j.val) x=field (8+j.val) x := by
    intro j x
    simp only [field,show (a+j.val)%10=(8+j.val)%10 by omega]
  have row (d : Nat) (hd : d<10) (x : Int) : field (a+d) x=field (8+d) x := base ⟨d,hd⟩ x
  have zero (x : Int) : field a x=field 8 x := by simpa using row 0 (by decide) x
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold east;rw [zero,zero,row 2 (by decide),row 2 (by decide),row 4 (by decide),row 4 (by decide),
      row 6 (by decide),row 6 (by decide)];decide +kernel
  · unfold west;rw [zero,row 2 (by decide),row 4 (by decide),row 6 (by decide)];decide +kernel
  · unfold west;rw [show a+2+2=a+4 by omega,show a+2+4=a+6 by omega,show a+2+6=a+8 by omega,
      row 2 (by decide),row 4 (by decide),row 6 (by decide),row 8 (by decide)];decide +kernel
  · unfold east;rw [row 2 (by decide),row 2 (by decide),row 4 (by decide),row 4 (by decide),
      row 6 (by decide),row 6 (by decide),row 8 (by decide),row 8 (by decide)];decide +kernel
  · intro s;rw [alternating,alternating,show (a+s)%2=(a+2+s)%2 by omega]

end Rule30Submission.PeriodTenControl
