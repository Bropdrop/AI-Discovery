import CounterProbe

namespace Rule30Submission.Ancestry
open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30Diagonals
open Rule30Submission.Collision Rule30Submission.CounterLift Rule30Submission.CounterProbe

/-- At the observed age, a nonempty pattern in a padded window is confined
    to [-d,d). This includes all four finite-patch counterprobes. -/
def Sparse (v : Row) (A d R : Nat) :=
  evol v A (-(d:Int))=true ∧
  ∀ x : Int, -(R:Int)≤x → x≤R → evol v A x=true → -(d:Int)≤x ∧ x<(d:Int)

def LeftGuard (v : Row) (A n : Nat) :=
  ∃ z : Int, -(n:Int)-2*A≤z ∧ z < -(n:Int) ∧ v z=true

def RightGuard (v : Row) (A n : Nat) :=
  ∃ z : Int, (n:Int)<z ∧ z≤(n:Int)+2*A ∧ v z=true

private theorem blank (s : Nat) (x : Int) : evol (fun _ => false) s x=false := by
  induction s generalizing x with
  | zero => rfl
  | succ s ih => simp [evol,ih,rule]

theorem ancestor (v : Row) (A d : Nat) (h : evol v A (-(d:Int))=true) :
    ∃ z : Int, -(d:Int)-A≤z ∧ z≤ -(d:Int)+A ∧ v z=true := by
  by_contra! none
  have white : evol v A (-(d:Int))=evol (fun _ => false) A (-(d:Int)) := by
    apply light
    intro z l r
    exact Bool.eq_false_iff.mpr (none z l r)
  rw [h,blank] at white
  contradiction

/-- Independently located left and right initial gaps of length 2A cannot surround
    the ancestors: they would isolate two black fronts at least 2A apart in the
    prescribed aged window. No assumption outside the observation window is needed. -/
theorem guard_pair (v : Row) (A d R l r : Nat) (sparse : Sparse v A d R) (narrow : d≤A)
    (hl : d+A≤l) (hr : d+A≤r) (bl : l+A≤R) (br : r+A≤R) :
    LeftGuard v A l ∨ RightGuard v A r := by
  classical
  by_contra! neither
  obtain ⟨z,lz,rz,hz⟩ := ancestor v A d sparse.1
  let B := (Finset.Icc (-(l:Int)) (r:Int)).filter (fun x => v x=true)
  have bz : z∈B := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hz⟩
  have non : B.Nonempty := ⟨z,bz⟩
  let u:= B.min' non
  let w:= B.max' non
  have hu : u∈B := Finset.min'_mem _ _
  have hw : w∈B := Finset.max'_mem _ _
  obtain ⟨iu,bu⟩ := Finset.mem_filter.mp hu
  obtain ⟨iw,bw⟩ := Finset.mem_filter.mp hw
  obtain ⟨ul,ur⟩ := Finset.mem_Icc.mp iu
  obtain ⟨wl,wr⟩ := Finset.mem_Icc.mp iw
  have uw : u≤w := Finset.min'_le B w hw
  have left : evol v A (u-A)=evol (one u) A (u-A) := by
    apply light
    intro x lx rx
    by_cases e : x=u
    · simp [e,one,bu]
    · have white : v x=false := by
        by_contra! nb
        have b : v x=true := by cases h : v x <;> simp_all
        by_cases inside : -(l:Int)≤x
        · have hx : x∈B := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨inside,by omega⟩,b⟩
          have lower : u≤x := Finset.min'_le _ _ hx
          omega
        · exact neither.1 ⟨x,by omega,by omega,b⟩
      simp [one,white,e]
  have right : evol v A (w+A)=evol (one w) A (w+A) := by
    apply light
    intro x lx rx
    by_cases e : x=w
    · simp [e,one,bw]
    · have white : v x=false := by
        by_contra! nb
        have b : v x=true := by cases h : v x <;> simp_all
        by_cases inside : x≤(r:Int)
        · have hx : x∈B := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,inside⟩,b⟩
          have upper : x≤w := Finset.le_max' _ _ hx
          omega
        · exact neither.2 ⟨x,by omega,by omega,b⟩
      simp [one,white,e]
  rw [translate,show u-(A:Int)-u= -(A:Int) by omega,cell_left_edge] at left
  rw [translate,show w+(A:Int)-w=(A:Int) by omega] at right
  have edge : cell A (A:Int)=true := by simpa [Ruliology.CellularAutomata.Rule30Diagonals.R] using R_zero A
  rw [edge] at right
  have lo := (sparse.2 (u-A) (by omega) (by omega) left).1
  have hi := (sparse.2 (w+A) (by omega) (by omega) right).2
  omega

/-- All admissible initial guards on one common side are occupied. The choice
    of side applies simultaneously to every radius, not individually per ring. -/
theorem one_side (v : Row) (A d R : Nat) (sparse : Sparse v A d R) (narrow : d≤A) :
    (∀ n, d+A≤n → n+A≤R → LeftGuard v A n) ∨
    (∀ n, d+A≤n → n+A≤R → RightGuard v A n) := by
  by_cases yes : ∀ n, d+A≤n → n+A≤R → LeftGuard v A n
  · exact Or.inl yes
  · push Not at yes
    obtain ⟨l,low,high,empty⟩ := yes
    exact Or.inr (fun n hn hr => (guard_pair v A d R l n sparse narrow low hn high hr).resolve_left empty)

end Rule30Submission.Ancestry
