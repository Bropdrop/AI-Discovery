import ClockRotate
import MonoidCore

namespace Rule30Submission.ClockInvariance
open ClockGraph ClockMonoid GraphLock

variable {Q : Type}

private def drive (w : List Bool) (t : Nat) := w.getD (t%w.length) false

/-- Forget the phase coordinate while retaining an arbitrary initial phase. -/
private theorem paths (A : Bool→Rel Q) (l : Q→Bool) (w : List Bool) (hw : 0<w.length) :
    Lock (Edge A w) (fun s=>l s.2) ↔ ∀p (q : Nat→Q),
      (∀t,A (drive w (p+t)) (q t) (q (t+1))) → EP (fun t=>l (q t)) := by
  constructor
  · intro locks p q path
    let v (t : Nat) : Fin w.length × Q := (⟨(p+t)%w.length,Nat.mod_lt _ hw⟩,q t)
    apply locks v
    intro t
    refine ⟨by dsimp [v];rw [Nat.mod_add_mod,Nat.add_assoc],?_⟩
    simpa only [v,drive,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (Nat.mod_lt _ hw),Option.getD_some] using path t
  · intro lock q path
    apply lock (q 0).1.val (fun t=>(q t).2)
    intro t
    have phase:=ClockRotate.phase A w q t (fun j _=>path j) t le_rfl
    unfold drive
    rw [←phase]
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (q t).1.isLt,Option.getD_some] using (path t).2

private theorem leftD (u v : List Bool) (i : Nat) (h : i<u.length) :
    (u++v).getD i false=u.getD i false := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left h]

private theorem rightD (u v : List Bool) (i : Nat) (h : u.length ≤ i) :
    (u++v).getD i false=v.getD (i-u.length) false := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right h]

private theorem letters (u v : List Bool) (t : Nat) (hw : 0<(u++v).length) :
    drive (v++u) (t+v.length)=drive (u++v) t := by
  let L:=u.length+v.length
  let k:=t%L
  have cap : k<L:=Nat.mod_lt _ (by simpa [L] using hw)
  have eq : (t+v.length)%L=(k+v.length)%L := (Nat.mod_add_mod ..).symm
  change (v++u).getD ((t+v.length)%(v++u).length) false=(u++v).getD (t%(u++v).length) false
  rw [show (v++u).length=L by simp [L,Nat.add_comm],show (u++v).length=L by simp [L],eq]
  change (v++u).getD ((k+v.length)%L) false=(u++v).getD k false
  by_cases short : k<u.length
  · rw [Nat.mod_eq_of_lt (by dsimp [L];omega),rightD _ _ _ (by omega),leftD _ _ _ short, Nat.add_sub_cancel]
  · have lower : u.length≤k := by omega
    have left : k-u.length<v.length := by dsimp [L] at cap; omega
    rw [show k+v.length=(k-u.length)+L by dsimp [L];omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by dsimp [L];omega),leftD _ _ _ left,rightD _ _ _ lower]

private theorem rotate_forward (A : Bool→Rel Q) (l : Q→Bool) (u v : List Bool)
    (source : Lock (Edge A (v++u)) (fun s=>l s.2)) : Lock (Edge A (u++v)) (fun s=>l s.2) := by
  by_cases hw : 0<(u++v).length
  · apply (paths A l _ hw).mpr
    have other : 0<(v++u).length := by simpa [Nat.add_comm] using hw
    intro p q law
    apply (paths A l _ other).mp source (p+v.length) q
    intro t
    rw [show p+v.length+t=p+t+v.length by omega,letters _ _ _ hw]
    exact law t
  · intro q _
    have e:=(q 0).1.isLt; omega

/-- Cyclically permuting a clock preserves locking of its entire phase graph. -/
theorem rotate (A : Bool→Rel Q) (l : Q→Bool) (u v : List Bool) :
    Lock (Edge A (u++v)) (fun s=>l s.2) ↔ Lock (Edge A (v++u)) (fun s=>l s.2) :=
  ⟨rotate_forward A l v u,rotate_forward A l u v⟩

/-- Duplicating a complete clock any positive number of times leaves the
set of possible observation histories invariant, including arbitrary initial phases. -/
theorem positive_power (A : Bool→Rel Q) (l : Q→Bool) (w : List Bool) (n : Nat) (hn : 0<n) :
    Lock (Edge A (copies w n)) (fun s=>l s.2) ↔ Lock (Edge A w) (fun s=>l s.2) := by
  by_cases hw : 0<w.length
  · have pos : 0<(copies w n).length := by rw [copies_length];exact Nat.mul_pos hw hn
    have eq (t : Nat) : drive (copies w n) t=drive w t := by
      simp only [drive,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (Nat.mod_lt _ pos),List.getElem?_eq_getElem (Nat.mod_lt _ hw),Option.getD_some]
      rw [copies_at _ hw _ _ (Nat.mod_lt _ pos)]
      simp
    rw [paths A l _ pos,paths A l _ hw]
    simp only [eq]
  · constructor <;> intro _ q _
    · have e:=(q 0).1.isLt; omega
    · have e:=(q 0).1.isLt
      have empty_ : (copies w n).length=0 := by rw [copies_length,show w.length=0 by omega,Nat.zero_mul]
      omega

end Rule30Submission.ClockInvariance
