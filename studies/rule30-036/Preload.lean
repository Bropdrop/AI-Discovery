import Ruliology.CellularAutomata.Rule30Realization
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic

namespace Rule30Submission.Preload
open Ruliology.CellularAutomata Rule30Jen Rule30Realization

abbrev Word (n : Nat) := Fin n→Bool
def blank : Int→Bool := fun _=>false

/-- Site zero carries the driver and sites 1,2,... are the kit's driven ray. -/
def site (R : Int→Bool) (c : Nat→Bool) (t : Nat) : Nat→Bool
  | 0 => c t
  | j+1 => rh R c t ((j+1:Nat):Int)

theorem tick (R : Int→Bool) (c : Nat→Bool) (t j : Nat) :
    site R c (t+1) (j+1)=rule (site R c t j) (site R c t (j+1)) (site R c t (j+2)) := by
  cases j with
  | zero => simp [site,rh]
  | succ j =>
    simp only [site,rh,Nat.cast_succ,add_sub_cancel_right,ite_eq_right (by omega :
      ¬((j:Int)+1+1=1))]

private theorem outside (c : Nat→Bool) (t j : Nat) (far : t<j) : site blank c t j=false := by
  induction t generalizing j with
  | zero => cases j with | zero => omega | succ j => rfl
  | succ t ih =>
    obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
    rw [tick,ih k (by omega),ih (k+1) (by omega),ih (k+2) (by omega)]
    rfl

private theorem far_initial (R : Int→Bool) (c d : Nat→Bool) (t j : Nat) (far : t<j) :
    site R c t j=site R d t j := by
  induction t generalizing j with
  | zero => cases j with | zero => omega | succ j => rfl
  | succ t ih =>
    obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
    rw [tick,tick,ih k (by omega),ih (k+1) (by omega),ih (k+2) (by omega)]

private theorem history (R : Int→Bool) (c d : Nat→Bool) (h : Nat)
    (row : ∀ j,0<j → site R c h j=site R d h j) : ∀ i<h,c i=d i := by
  induction h with
  | zero => omega
  | succ h ih =>
    let f:=site R c h
    let g:=site R d h
    have left (j : Nat) (one : f (j+1)=g (j+1)) (two : f (j+2)=g (j+2)) : f j=g j := by
      have same:=row (j+1) (by omega)
      rw [tick,tick] at same
      change rule (f j) (f (j+1)) (f (j+2))=rule (g j) (g (j+1)) (g (j+2)) at same
      rw [one,two] at same
      exact Bool.xor_left_inj.mp same
    have suffix (n : Nat) (room : n≤h+1) : ∀ j,h+1-n≤j → f j=g j := by
      induction n with
      | zero => intro j large; exact far_initial R c d h j (by omega)
      | succ n prev =>
        intro j large
        exact left j (prev (by omega) _ (by omega)) (prev (by omega) _ (by omega))
    have full (j : Nat) : f j=g j := suffix (h+1) le_rfl j (by omega)
    intro i early
    by_cases now : i=h
    · subst i; exact full 0
    · exact ih (fun j _=>full j) i (by omega)

def splice {h : Nat} (w : Word h) (c : Nat→Bool) (t : Nat) : Bool :=
  if small : t<h then w ⟨t,small⟩ else c (t-h)

def loadFrom (R : Int→Bool) (h : Nat) (w : Word h) (i : Fin h) :=
  site R (splice w (fun _=>false)) h (i.val+1)

def load := loadFrom blank

/-- Independently of every bit of the fixed initial row, a duration-h
driver word parametrizes the final h eastern sites bijectively. -/
theorem bijection_from (R : Int→Bool) (h : Nat) : Function.Bijective (loadFrom R h) := by
  apply Finite.injective_iff_bijective.mp
  intro u v eq
  let c:=splice u (fun _=>false)
  let d:=splice v (fun _=>false)
  have row (j : Nat) (positive : 0<j) : site R c h j=site R d h j := by
    by_cases near : j≤h
    · obtain ⟨a,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
      exact congrFun eq ⟨a,by omega⟩
    · exact far_initial R c d h j (by omega)
  funext i
  simpa only [c,d,splice,dite_eq_left i.isLt] using history R c d h row i.val i.isLt

/-- From blank this parametrizes the entire positive row: every site
beyond the controlled width stays white by finite propagation. -/
theorem bijection (h : Nat) : Function.Bijective (load h) := bijection_from blank h

private theorem same_drive (R : Int→Bool) (c d : Nat→Bool) (h : Nat)
    (same : ∀ t<h,c t=d t) : ∀ j,0<j → site R c h j=site R d h j := by
  induction h with
  | zero => intro j pos; cases j with | zero => omega | succ j => rfl
  | succ h ih =>
    have all_ (j : Nat) : site R c h j=site R d h j := by
      cases j with
      | zero => exact same h (by omega)
      | succ j => exact ih (fun t ht=>same t (by omega)) _ (by omega)
    intro j pos
    obtain ⟨a,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
    rw [tick,tick,all_,all_,all_]

theorem terminal {h : Nat} (w : Word h) (c : Nat→Bool) :
    (∀ i : Fin h,site blank (splice w c) h (i.val+1)=load h w i) ∧
      (∀ j,h<j → site blank (splice w c) h j=false) := by
  constructor
  · intro i
    exact same_drive blank _ _ h (fun t ht=>by simp [splice,ht]) _ (by omega)
  · exact outside _ h

/-- If both interventions have the same positive row at restart, a common
future driver reproduces the entire right half at every subsequent time. -/
theorem restart (R : Int→Bool) (a c : Nat→Bool) (h : Nat)
    (tail_ : ∀ t,a (h+t)=c t)
    (row : ∀ j,0<j → site blank a h j=R (j:Int)) :
    ∀ t j,site blank a (h+t) j=site R c t j := by
  intro t
  induction t with
  | zero =>
    intro j
    cases j with
    | zero => exact tail_ 0
    | succ j => simpa [site,rh] using row (j+1) (by omega)
  | succ t ih =>
    intro j
    cases j with
    | zero => exact tail_ (t+1)
    | succ j =>
      rw [show h+(t+1)=h+t+1 by omega,tick,tick,ih,ih,ih]

/-- A common driving prelude leaves the entire exterior beyond the later
duration identical, whatever the two subsequent control words are. -/
theorem exterior (R : Int→Bool) (a b : Nat→Bool) (p h : Nat) (same : ∀ t<p,a t=b t)
    (j : Nat) (far : h<j) : site R a (p+h) j=site R b (p+h) j := by
  induction h generalizing j with
  | zero => exact same_drive R a b p same j far
  | succ h ih =>
    obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
    rw [show p+(h+1)=p+h+1 by omega,tick,tick,ih k (by omega),ih (k+1) (by omega),ih (k+2) (by omega)]

/-- Install a specified positive prefix before a fixed future clock while
retaining every bit of a previously prescribed driving prefix. -/
theorem steer_before (p W T : Nat) (room : p+W≤T) (lead clock : Nat→Bool) (target : Word W) :
    ∃ a : Nat→Bool,(∀ t<p,a t=lead t) ∧ (∀ t,a (T+t)=clock t) ∧
      ∀ i : Fin W,site blank a T (i.val+1)=target i := by
  let m:=T-W
  have span : m+W=T := by dsimp [m]; omega
  let R (x : Int):=site blank lead m x.toNat
  obtain ⟨w,fills⟩:=(bijection_from R W).surjective target
  let d:=splice w clock
  let a:=splice (h:=m) (fun i=>lead i.val) d
  have first_ (t : Nat) (less : t<m) : a t=lead t := by simp [a,splice,less]
  have begins (t : Nat) : a (m+t)=d t := by simp [a,splice]
  have initial (j : Nat) (pos : 0<j) : site blank a m j=R (j:Int) := by
    simpa only [R,Int.toNat_natCast] using same_drive blank a lead m first_ j pos
  refine ⟨a,fun t ht=>first_ t (by dsimp [m]; omega),?_,?_⟩
  · intro t
    rw [←span,Nat.add_assoc,begins]
    simp [d,splice]
  · intro i
    rw [←span,restart R a d m begins initial]
    have same:=same_drive R d (splice w (fun _=>false)) W
      (fun t ht=>by simp [d,splice,ht]) (i.val+1) (by omega)
    exact same.trans (congrFun fills i)

def Mask (R : Int→Bool) (c : Nat→Bool) (t : Nat) := c t || site R c t 1

def FiniteRight (R : Int→Bool) := ∃ h : Nat,∀ j : Nat,h<j → R (j:Int)=false

private theorem shifted (f : Nat→Bool) (h : Nat) :
    EventuallyPeriodic (fun t=>f (h+t)) ↔ EventuallyPeriodic f := by
  constructor
  · rintro ⟨T,P,pos,eq⟩
    refine ⟨h+T,P,pos,fun t late=>?_⟩
    have x:=eq (t-h) (by omega)
    simpa only [show h+(t-h+P)=t+P by omega,show h+(t-h)=t by omega] using x
  · rintro ⟨T,P,pos,eq⟩
    exact ⟨T,P,pos,fun t late=>by simpa only [Nat.add_assoc] using eq (h+t) (by omega)⟩

private theorem from_row (R : Int→Bool) (h : Nat) (c : Nat→Bool)
    (bounded : ∀ j : Nat,h<j → R (j:Int)=false) :
    ∃ w : Word h,∀ t,Mask blank (splice w c) (h+t)=Mask R c t := by
  obtain ⟨w,word⟩:=(bijection h).surjective (fun i=>R ((i.val+1:Nat):Int))
  have tail_ (t : Nat) : splice w c (h+t)=c t := by simp [splice]
  have row (j : Nat) (pos : 0<j) : site blank (splice w c) h j=R (j:Int) := by
    by_cases near : j≤h
    · obtain ⟨i,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
      exact ((terminal w c).1 ⟨i,by omega⟩).trans (congrFun word ⟨i,by omega⟩)
    · exact ((terminal w c).2 _ (by omega)).trans (bounded _ (by omega)).symm
  exact ⟨w,fun t=>by rw [Mask,Mask,tail_,restart R _ c h tail_ row]⟩

/-- For each fixed future driver, finite starts are equivalent to the
blank start with an arbitrary finite driver prelude. The tail can in
particular be any specified periodic word with any specified phase. -/
theorem finite_iff_preloaded (c : Nat→Bool) :
    (∀ R,FiniteRight R → EventuallyPeriodic (Mask R c)) ↔
      ∀ h,∀ w : Word h,EventuallyPeriodic (Mask blank (splice w c)) := by
  constructor
  · intro all_ h w
    let a:=splice w c
    let R:=fun j:Int=>site blank a h j.toNat
    have fin : FiniteRight R := ⟨h,fun j hj=>by simpa only [R,Int.toNat_natCast] using outside a h j hj⟩
    have tail_ (t : Nat) : a (h+t)=c t := by simp [a,splice]
    have row (j : Nat) (_ : 0<j) : site blank a h j=R (j:Int) := by simp [R]
    apply (shifted _ h).mp
    have same : (fun t=>Mask blank a (h+t))=Mask R c := funext (fun t=>by
      rw [Mask,Mask,tail_,restart R a c h tail_ row])
    rw [show splice w c=a from rfl,same]
    exact all_ R fin
  · intro all_ R fin
    obtain ⟨h,limited⟩:=fin
    obtain ⟨w,same⟩:=from_row R h c limited
    rw [←funext same]
    exact (shifted _ h).mpr (all_ h w)

end Rule30Submission.Preload
