import EasternOverlap

namespace Rule30Submission.EasternOverlapCase
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission.EasternFront Rule30Submission.EasternRay Rule30Submission.EasternOverlap

private def clip (f : Int→Bool) : List Bool := [f (-2),f (-1),f 0,f 1,f 2]
private def packed (t : Nat) (p : Int) := (Rule30Window.row 60 t).testBit (p+60).toNat
private theorem evalClip (t : Nat) (ht : t≤60) : clip (cell t)=clip (packed t) := by
  have h (p : Int) (hp : -60≤p) : cell t p=packed t p := by
    have bit:=Rule30Window.row_testBit 60 t ht (p+60).toNat
    simpa [packed,Int.toNat_of_nonneg (show 0≤p+60 by omega)] using bit.symm
  unfold clip
  rw [h (-2) (by decide),h (-1) (by decide),h 0 (by decide),h 1 (by decide),h 2 (by decide)]

private theorem selected (x y z : Int→Bool)
    (cx : clip x=[true,true,true,false,true]) (cy : clip y=[false,true,true,true,true])
    (cz : clip z=[true,true,true,false,false]) : Arrives x y 0 2 := by
  simp only [clip,List.cons.injEq,and_true] at cx cy cz
  obtain ⟨X0,X1,X2,X3,X4⟩:=cx
  obtain ⟨Y0,Y1,Y2,Y3,Y4⟩:=cy
  obtain ⟨Z0,Z1,Z2,Z3,Z4⟩:=cz
  have wx : Timing.westAt x y 0 0 2 := by
    refine ⟨?_,by change x (-2)≠y (-2);simp [X0,Y0]⟩
    intro n hn
    interval_cases n <;> simp_all [evol]
  have wy : Timing.westAt y z 0 0 2 := by
    refine ⟨?_,by change y (-2)≠z (-2);simp [Y0,Z0]⟩
    intro n hn
    interval_cases n <;> simp_all [evol]
  have ex : First (half x 0) (half y 0) 0 1 :=
    ⟨by decide,fun n h=>by interval_cases n;change x 0=y 0;rw [X2,Y2],
     by change x 1≠y 1;simp [X3,Y3]⟩
  have ey : First (half y 0) (half z 0) 0 1 :=
    ⟨by decide,fun n h=>by interval_cases n;change y 0=z 0;rw [Y2,Z2],
     by change y 1≠z 1;simp [Y3,Z3]⟩
  have alt:=forced_arrival x y z 0 1 wx wy ex ey X2 Y3 (by change x 2≠z 2;simp [X4,Z4])
  rcases alt with ⟨_,h⟩|⟨h,_⟩
  · exact h
  · change z 2=true at h;rw [Z4] at h;contradiction

private theorem launch (a : Nat) : ∀n j, evol (cell a) n j=cell (a+n) j := by
  intro n
  induction n with
  | zero => simp [evol]
  | succ n ih => intro j;rw [show a+(n+1)=a+n+1 by omega,evol,cell,ih,ih,ih]

/-- The short side selected by the nonlinear overlap test in the equally
spaced launch triple (42,51,60) is the first one. Only the three five-cell
launch slices enter the proof of its first center mismatch. -/
theorem singleton_first_pair :
    (∀s<2,cell (42+s) 0=cell (51+s) 0) ∧ cell 44 0≠cell 53 0 := by
  have x : clip (packed 42)=[true,true,true,false,true] := by decide +kernel
  have y : clip (packed 51)=[false,true,true,true,true] := by decide +kernel
  have z : clip (packed 60)=[true,true,true,false,false] := by decide +kernel
  obtain ⟨pre,end_⟩:=selected _ _ _ ((evalClip 42 (by decide)).trans x) ((evalClip 51 (by decide)).trans y)
    ((evalClip 60 le_rfl).trans z)
  exact ⟨fun s h=>by simpa only [launch] using pre s h,by simpa only [launch] using end_⟩

end Rule30Submission.EasternOverlapCase
