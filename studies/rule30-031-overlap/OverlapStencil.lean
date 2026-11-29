import R030

namespace Rule30Submission.OverlapStencil
open Rule30Submission.Collision
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open scoped symmDiff
abbrev Bit := ZMod 2
abbrev Mask := Finset (Nat × Int)

def read (q : Nat → Int → Bit) (m : Mask) := ∑ p ∈ m, q p.1 p.2

theorem read_add (q : Nat→Int→Bit) (a b : Mask) :
    read q (a ∆ b) = read q a + read q b := by
  classical
  let f (p : Nat×Int) := q p.1 p.2
  have aa := Finset.sum_sdiff_eq_sub (f:=f) (Finset.inter_subset_left (s₁:=a) (s₂:=b))
  have bb := Finset.sum_sdiff_eq_sub (f:=f) (Finset.inter_subset_right (s₁:=a) (s₂:=b))
  rw [show a \ (a∩b) = a \ b by ext; simp] at aa
  rw [show b \ (a∩b) = b \ a by ext; simp] at bb
  change ∑ p ∈ a ∆ b, f p = _
  rw [Finset.symmDiff_def,Finset.sum_union disjoint_sdiff_sdiff,aa,bb]
  change _ = (∑ p ∈ a,f p) + ∑ p ∈ b,f p
  generalize (∑ p ∈ a,f p) = A
  generalize (∑ p ∈ b,f p) = B
  generalize (∑ p ∈ a ∩ b,f p) = I
  have z := CharTwo.add_self_eq_zero I
  linear_combination -z

/-- Source mask required to replace the pair at positions ±r, time t, by
    a temporal filter at the stationary center. Boundary radius zero is a
    doubled center and has no correction. -/
def taps : Nat→Nat→Mask
  | 0,_ => ∅
  | 1,t => {(t,0)}
  | r+2,t => taps (r+1) (t+1) ∆ taps (r+1) t ∆ taps r t ∆
      {(t,-((r+1:Nat):Int))} ∆ {(t,((r+1:Nat):Int))}

def temporal (v : Nat→Bit) : Nat→Nat→Bit
  | 0,_ => 0
  | 1,t => v (t+1)+v t
  | r+2,t => temporal v (r+1) (t+1)+temporal v (r+1) t+temporal v r t

/-- Exact driven reduction; the correction belongs to the same stationary
    observer for every spatial radius and every temporal phase. -/
theorem reduction (v q : Nat→Int→Bit)
    (law : ∀ t x,v (t+1) x=v t (x-1)+v t x+v t (x+1)+q t x) (r t : Nat) :
    v t (-(r:Int))+v t (r:Int) = temporal (fun s=>v s 0) r t + read q (taps r t) := by
  induction r using Nat.twoStepInduction generalizing t with
  | zero => simp [temporal,taps,read,CharTwo.add_self_eq_zero]
  | one =>
    simp only [temporal,taps,read,Finset.sum_singleton,Nat.cast_one]
    rw [law]
    simp only [Int.zero_sub,Int.zero_add]
    abel_nf
    simp [two_mul,CharTwo.add_self_eq_zero]
  | more r ih jh =>
    rw [temporal,taps,read_add,read_add,read_add,read_add]
    have single (s : Nat) (x : Int) : read q {(s,x)}=q s x := by simp [read]
    rw [single,single]
    have a := jh (t+1)
    have b := jh t
    have c := ih t
    rw [law,law] at a
    simp only [Nat.cast_succ] at *
    rw [show -((r:Int)+1)-1= -((r+1)+1) by omega,
        show -((r:Int)+1)+1= -(r:Int) by omega,show (r:Int)+1-1=(r:Int) by omega] at a
    linear_combination (norm := (ring_nf; simp [show (2:Bit)=0 by decide])) a+b+c

private theorem edge' (r t : Nat) (p : Nat×Int) :
    (p∈taps r t → -((r:Int)-1)≤p.2) ∧
    (0<r → p.2= -((r:Int)-1) → (p∈taps r t ↔ p.1=t)) := by
  induction r using Nat.twoStepInduction generalizing t with
  | zero => simp [taps]
  | one => simp [taps,Prod.ext_iff]; aesop
  | more r ih jh =>
    obtain ⟨aa,_⟩ := jh (t+1)
    obtain ⟨bb,_⟩ := jh t
    obtain ⟨cc,_⟩ := ih t
    simp only [taps,Finset.mem_symmDiff,Finset.mem_singleton,Prod.ext_iff,Nat.cast_succ] at *
    constructor
    · intro h
      by_contra! w
      have A : p∉taps (r+1) (t+1) := fun u=>by have := aa u; omega
      have B : p∉taps (r+1) t := fun u=>by have := bb u; omega
      have C : p∉taps r t := fun u=>by have := cc u; omega
      simp only [A,B,C,false_and,or_false,false_or,not_false_eq_true,and_true] at h
      omega
    · intro pos e
      have A : p∉taps (r+1) (t+1) := fun u=>by have := aa u; omega
      have B : p∉taps (r+1) t := fun u=>by have := bb u; omega
      have C : p∉taps r t := fun u=>by have := cc u; omega
      simp only [A,B,C,show p.2= -((r:Int)+1) by omega,show -((r:Int)+1)≠(r:Int)+1 by omega,
        and_true,and_false,false_and,or_false,false_or,not_false_eq_true]

/-- A radius-(r+1) correction has exactly one tap on its outer western
    source column. Its time is precisely the observation time. -/
theorem edge (s t r : Nat) : (s,-(r:Int))∈taps (r+1) t ↔ s=t := by
  apply (edge' (r+1) t _).2 (by omega)
  simp

def combined : List (Nat×Nat) → Mask
  | [] => ∅
  | (t,r)::xs => taps (r+1) t ∆ combined xs

private theorem misses (xs : List (Nat×Nat)) (t r : Nat)
    (others : ∀ p∈xs,p.2<r ∨ (p.2=r ∧ p.1≠t)) :
    (t,-(r:Int))∉combined xs := by
  induction xs with
  | nil => simp [combined]
  | cons p xs ih =>
    obtain ⟨s,k⟩ := p
    have skip : (t,-(r:Int))∉taps (k+1) s := by
      obtain h|⟨h,n⟩ := others (s,k) (by simp)
      · intro a
        have bound := (edge' (k+1) s (t,-(r:Int))).1 a
        simp only [Nat.cast_succ] at bound h
        omega
      · change k=r at h
        subst k
        rw [edge]
        exact Ne.symm n
    simp [combined,Finset.mem_symmDiff,skip,ih (fun p hp=>others p (by simp [hp]))]

/-- All normalized radius/time corrections are independent when tested
    on genuine finite seeds. A maximal remaining radius and any one of
    its selected times suffice, regardless of temporal overlap or parity. -/
theorem genuine_separation (xs : List (Nat×Nat)) (t r : Nat)
    (others : ∀ p∈xs,p.2<r ∨ (p.2=r ∧ p.1≠t)) :
    ∃ l h : Int,l<h ∧ (readMask (combined ((t,r)::xs)) (one l)≠0 ∨
      readMask (combined ((t,r)::xs)) (one h)≠0 ∨
      readMask (combined ((t,r)::xs)) (two l h)≠0) := by
  apply separation
  refine ⟨(t,-(r:Int)),?_⟩
  exact Finset.mem_symmDiff.mpr (Or.inl ⟨(edge t t r).mpr rfl,misses xs t r others⟩)

/-- A positive shift difference of any normalized nonempty family also
    separates some genuine sparse seed. Choose the largest radius and,
    among its times, the latest. Its delayed copy has a unique outer tap. -/
theorem lag_separation (xs : List (Nat×Nat)) (t r P : Nat) (pos : 0<P)
    (prior : ∀ p∈xs,p.2<r ∨ (p.2=r ∧ p.1<t)) :
    let all := (t,r) :: (xs.map (fun p=>(p.1+P,p.2)) ++ xs)
    ∃ l h : Int,l<h ∧ (readMask (combined ((t+P,r)::all)) (one l)≠0 ∨
      readMask (combined ((t+P,r)::all)) (one h)≠0 ∨
      readMask (combined ((t+P,r)::all)) (two l h)≠0) := by
  apply genuine_separation
  intro p hp
  simp only [List.mem_cons,List.mem_append,List.mem_map] at hp
  rcases hp with h|⟨a,mem,rfl⟩|mem
  · subst p
    exact Or.inr ⟨rfl,by simp; omega⟩
  · have k:=prior a mem
    rcases k with k|⟨k,l⟩
    · exact Or.inl k
    · exact Or.inr ⟨k,by simp only; omega⟩
  · rcases prior p mem with k|⟨k,l⟩
    · exact Or.inl k
    · exact Or.inr ⟨k,by omega⟩

theorem combined_read (xs : List (Nat×Nat)) (u : Row) :
    readMask (combined xs) u = (xs.map (fun p=>readMask (taps (p.2+1) p.1) u)).sum := by
  induction xs with
  | nil => simp [combined,readMask]
  | cons p xs ih =>
    obtain ⟨t,r⟩ := p
    change read (fun n x=>fieldBit (bond u n x)) (taps (r+1) t ∆ combined xs) = _
    rw [read_add]
    simpa only [List.map_cons,List.sum_cons,read,readMask] using congrArg (fun z=>readMask (taps (r+1) t) u+z) ih

/-- Exact nonlinear specialization for every Rule 30 seed, including the singleton. -/
theorem actual (u : Row) (r t : Nat) :
    fieldBit (evol u t (-(r:Int))) +
      fieldBit (evol u t (r:Int)) =
    temporal (fun s => fieldBit (evol u s 0)) r t +
      readMask (taps r t) u := by
  apply reduction (fun t x => fieldBit (evol u t x))
    (fun t x => fieldBit (bond u t x))
  intro n x
  change fieldBit (rule _ _ _)=_
  exact (by decide : ∀ a b c : Bool,
    fieldBit (rule a b c)=
    fieldBit a+fieldBit b+fieldBit c+fieldBit (b && c)) _ _ _

end Rule30Submission.OverlapStencil
