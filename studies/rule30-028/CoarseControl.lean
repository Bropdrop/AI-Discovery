import Live21

namespace Rule30Submission.CoarseControl
open Ruliology.CellularAutomata Rule30Jen Rule30Diagonals Rule30RightPeriods

-- Move a fixed right-diagonal sample from the aligned restart back to its small base row.
private theorem sample (d : Nat) (phase : 256∣d) (t j : Nat) (small : j≤22)
    (room : j≤2*t) (x : Int) (site : x=(t:Int)+d-j) :
    cell (t+d) x=(Rule30Window.row t t).testBit (2*t-j) := by
  have clock (q : Nat) : R j (t+256*q)=R j t := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show t+256*(q+1)=t+256*q+256 by omega,(per_mono_all (j:=22) per_23 j small) _,ih]
  obtain ⟨q,rfl⟩ := phase
  rw [Rule30Window.row_testBit _ _ le_rfl]
  have h := clock q
  simp only [R] at h
  rwa [show x=((t+256*q:Nat):Int)-j by omega,
    show ((2*t-j:Nat):Int)-t=(t:Int)-j by omega]

/-- Two cells inside the ordered eastern cut, one proposed coarse Rule 30 step
    predicts black from (white, black, white), but the true two-tick output is white. -/
theorem inside (d : Nat) (phase : 256∣d) :
    let A:=18+d; let x:=(d:Int)-2
    (cell A (x-2),cell A x,cell A (x+2),cell (A+2) x)=(false,true,false,false) ∧
      cell (A+2) x≠rule (cell A (x-2)) (cell A x) (cell A (x+2)) := by
  dsimp only
  rw [show 18+d+2=20+d by omega,
    sample d phase 18 22 (by decide) (by decide) _ (by omega),
    sample d phase 18 20 (by decide) (by decide) _ (by omega),
    sample d phase 18 18 (by decide) (by decide) _ (by omega),
    sample d phase 20 22 (by decide) (by decide) _ (by omega)]
  decide +kernel

private theorem neighbors (d : Nat) (phase : 256∣d) :
    let A:=18+d; let x:=(d:Int)+4; let y:=(d:Int)+6
    (cell A (x-2),cell A x,cell A (x+2),cell (A+2) x)=(true,true,true,true) ∧
    (cell A (y-2),cell A y,cell A (y+2),cell (A+2) y)=(true,true,true,false) := by
  dsimp only
  rw [show 18+d+2=20+d by omega,show (d:Int)+4-2=(d:Int)+2 by omega,
    show (d:Int)+4+2=(d:Int)+6 by omega,show (d:Int)+6-2=(d:Int)+4 by omega,
    show (d:Int)+6+2=(d:Int)+8 by omega]
  rw [sample d phase 18 16 (by decide) (by decide) ((d:Int)+2) (by omega),
    sample d phase 18 14 (by decide) (by decide) ((d:Int)+4) (by omega),
    sample d phase 18 12 (by decide) (by decide) ((d:Int)+6) (by omega),
    sample d phase 18 10 (by decide) (by decide) ((d:Int)+8) (by omega),
    sample d phase 20 16 (by decide) (by decide) ((d:Int)+4) (by omega),
    sample d phase 20 14 (by decide) (by decide) ((d:Int)+6) (by omega)]
  decide +kernel

/-- Even allowing a different rule at each restart, no spatially homogeneous
    radius-one rule on the even cells predicts their whole two-tick row.
    Sites d+4 and d+6 have identical coarse neighborhoods and opposite outputs. -/
theorem no_radius_one (d : Nat) (phase : 256∣d) :
    ¬∃ F : Bool → Bool → Bool → Bool, ∀ x : Int, Even x →
      cell (18+d+2) x=F (cell (18+d) (x-2)) (cell (18+d) x) (cell (18+d) (x+2)) := by
  rintro ⟨F,h⟩
  obtain ⟨q,rfl⟩ := phase
  have x := h ((↑(256*q):Int)+4) ⟨128*(q:Int)+2,by omega⟩
  have y := h ((↑(256*q):Int)+6) ⟨128*(q:Int)+3,by omega⟩
  obtain ⟨a,b⟩ := neighbors (256*q) (dvd_mul_right _ _)
  simp only [Prod.mk.injEq] at a b
  rw [a.1,a.2.1,a.2.2.1,a.2.2.2] at x
  rw [b.1,b.2.1,b.2.2.1,b.2.2.2] at y
  exact Bool.noConfusion (x.trans y.symm)

end Rule30Submission.CoarseControl
