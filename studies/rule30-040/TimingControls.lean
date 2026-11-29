import TimingCertificate

namespace Rule30Submission.TimingControls
open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30FiniteMaskedJen
open Rule30Submission.Timing Rule30Submission.TimingCertificate

def single (z : Int) (j : Int) : Bool := decide (j=z)

private theorem support (z : Int) (t : Nat) :
    (∀j,j<z-t ∨ z+t<j → evol (single z) t j=false) ∧
      evol (single z) t (z-t)=true ∧ evol (single z) t (z+t)=true := by
  induction t with
  | zero => simp [single,evol]
  | succ t ih =>
    constructor
    · intro j h
      rw [evol,ih.1 (j-1) (by omega),ih.1 j (by omega),ih.1 (j+1) (by omega)]
      rfl
    · constructor
      · rw [evol,ih.1 (z-((t+1:Nat):Int)-1) (by omega),ih.1 _ (by omega),
          show z-((t+1:Nat):Int)+1=z-(t:Int) by omega,ih.2.1];rfl
      · rw [evol,show z+((t+1:Nat):Int)-1=z+(t:Int) by omega,ih.2.2,
          ih.1 (z+((t+1:Nat):Int)) (by omega),ih.1 (z+((t+1:Nat):Int)+1) (by omega)];rfl

private theorem white (t : Nat) : ∀p : Int,evol (fun _=>false) t p=false := by
  induction t with
  | zero => intro p;rfl
  | succ t ih => intro p;rw [evol,ih,ih,ih];rfl

/-- For every positive depth L, comparing a singleton at -L with vacuum
makes both the centers and masks agree through tick L-1, then the centers
split at tick L. This supplies the endpoint required in the timing iff. -/
theorem horizon (L : Nat) (_pos : 0<L) :
    let x:=single (-(L:Int)); let y:=fun (_:Int)=>false
    westAt x y 0 0 L ∧
    (∀s<L,evol x s 0=evol y s 0 ∧ orCol x 0 s=orCol y 0 s) ∧
    evol x L 0≠evol y L 0 := by
  dsimp only
  refine ⟨⟨fun j h=>?_,?_⟩,fun s h=>?_,?_⟩
  · change decide (0-(j:Int)= -(L:Int))=false
    exact decide_eq_false (by omega)
  · change decide (0-(L:Int)= -(L:Int))≠false;simp
  · have c:= (support (-(L:Int)) s).1 0 (by omega)
    have e:= (support (-(L:Int)) s).1 1 (by omega)
    simp [orCol,c,e,white]
  · have now:=(support (-(L:Int)) L).2.2
    rw [show -(L:Int)+L=0 by omega] at now
    simp [now,white]

/-- A depth-(L-1) east match cannot replace the required depth-L match:
two genuine translated singleton launches agree at the center through L.
At time L-1 exactly one of their right neighbors is black. -/
theorem east_depth (L : Nat) (pos : 0<L) :
    let x:=single (-(L:Int)); let y:=single (L:Int)
    westAt x y 0 0 L ∧ (∀j : Nat,j<L → x j=y j) ∧
      (∀s≤L,evol x s 0=evol y s 0) ∧ maskAt x y 0 (L-1) := by
  dsimp only
  have face : westAt (single (-(L:Int))) (single (L:Int)) 0 0 L := by
    constructor
    · intro j hj;change decide (0-(j:Int)= -(L:Int))=decide (0-(j:Int)=(L:Int))
      rw [decide_eq_false (by omega),decide_eq_false (by omega)]
    · change decide (0-(L:Int)= -(L:Int))≠decide (0-(L:Int)=(L:Int))
      rw [decide_eq_false (by omega : 0-(L:Int)≠(L:Int)),decide_eq_true (by omega)];decide
  have center (s : Nat) (h : s≤L) : evol (single (-(L:Int))) s 0=evol (single (L:Int)) s 0 := by
    by_cases early : s<L
    · rw [(support (-(L:Int)) s).1 0 (by omega),(support (L:Int) s).1 0 (by omega)]
    · have hit:s=L:=by omega
      subst s
      simpa using (support (-(L:Int)) L).2.2.trans (support (L:Int) L).2.1.symm
  refine ⟨face,fun j h=>?_, center,(first_iff _ _ _ _ (fun s hs=>center s (by omega))).mpr (by simpa [show L-1+1=L by omega] using face)⟩
  change decide ((j:Int)= -(L:Int))=decide ((j:Int)=(L:Int)); rw [decide_eq_false (by omega),decide_eq_false (by omega)]

end Rule30Submission.TimingControls
