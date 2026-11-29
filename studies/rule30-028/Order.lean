import CounterCone
import Live21

namespace Rule30Submission.Order
open Ruliology.CellularAutomata Rule30Jen Rule30Diagonals Rule30RightPeriods Rule30Realization
open Rule30Submission.SourceMemory Rule30Submission.Scale Rule30Submission.Interior

/-- Change one initial bit when e is true. -/
def edit (v : Field) (p : Int) (e : Bool) (x : Int) := xor (v x) (decide (x=p) && e)

private theorem restart (A s : Nat) (x : Int) : evol (cell A) s x=cell (A+s) x := by
  induction s generalizing x with
  | zero => rfl
  | succ s ih => simp only [evol,cell,ih]; rfl

private theorem outside (v : Field) (p : Int) (e : Bool) (s : Nat) (x : Int)
    (away : x+s<p ∨ p<x-s) : evol (edit v p e) s x=evol v s x := by
  induction s generalizing x with
  | zero => simp [edit,evol,show x≠p by omega]
  | succ s ih =>
    simp only [evol,ih (x-1) (by omega),ih x (by omega),ih (x+1) (by omega)]

private theorem right (v : Field) (p : Int) (e : Bool) (s : Nat) :
    evol (edit v p e) s (p+s)=xor (evol v s (p+s)) e := by
  induction s with
  | zero => simp [evol,edit]
  | succ s ih =>
    simp only [evol,show p+((s+1:Nat):Int)-1=p+s by omega,ih,
      outside v p e s (p+((s+1:Nat):Int)) (by omega),
      outside v p e s (p+((s+1:Nat):Int)+1) (by omega)]
    exact (by decide : ∀ a b c d : Bool, rule (xor a d) b c=xor (rule a b c) d) _ _ _ _

private theorem left_step (v : Field) (p : Int) (e : Bool) (s : Nat) :
    xor (evol (edit v p e) (s+1) (p-((s+1:Nat):Int))) (evol v (s+1) (p-((s+1:Nat):Int))) =
      (!evol v s (p-((s+1:Nat):Int)) && xor (evol (edit v p e) s (p-s)) (evol v s (p-s))) := by
  simp only [evol, outside v p e s (p-((s+1:Nat):Int)-1) (by omega),
    outside v p e s (p-((s+1:Nat):Int)) (by omega),show p-((s+1:Nat):Int)+1=p-s by omega]
  exact (by decide : ∀ a b c d : Bool, xor (rule a b c) (rule a b d)=(!b && xor c d)) _ _ _ _

private theorem blocked (v : Field) (p : Int) (e : Bool) (closed : evol v 1 (p-2)=true)
    (s : Nat) (old : 2≤s) : evol (edit v p e) s (p-s)=evol v s (p-s) := by
  obtain ⟨n,rfl⟩ : ∃ n,s=2+n := ⟨s-2,by omega⟩
  induction n with
  | zero =>
    have h := left_step v p e 1
    change xor (evol (edit v p e) 2 (p-2)) (evol v 2 (p-2))=(!evol v 1 (p-2) && _) at h
    rw [closed] at h
    exact (by decide : ∀ a b : Bool,xor a b=false → a=b) _ _ h
  | succ n ih =>
    have h := left_step v p e (2+n)
    rw [ih (by omega),Bool.xor_self,Bool.and_false] at h
    exact (by decide : ∀ a b : Bool,xor a b=false → a=b) _ _ h

/-- The complete true row, with independent endpoint toggles and the interior unchanged. -/
def probe (d : Nat) (w e : Bool) := edit (edit (cell (18+d)) (-(d:Int)) w) (d:Int) e

private theorem close_east (d : Nat) (w : Bool) (large : 256≤d) (phase : 256∣d) :
    evol (edit (cell (18+d)) (-(d:Int)) w) 1 ((d:Int)-2)=true := by
  rw [outside _ _ _ _ _ (by omega),restart]
  have hit := Rule30Submission.Live21.live d phase
  change (cell (18+d+1) (((18+d+1:Nat):Int)-21) && _)=true at hit
  rw [show ((18+d+1:Nat):Int)-21=(d:Int)-2 by omega] at hit
  exact (Bool.and_eq_true_iff.mp hit).1

private theorem east_white (d : Nat) (phase : 256∣d) :
    cell (18+d) (d:Int)=false ∧ cell (18+d) ((d:Int)-1)=false := by
  have period (j : Nat) (small : j≤22) : R j (18+d)=R j 18 := by
    obtain ⟨q,rfl⟩ := phase
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show 18+256*(q+1)=18+256*q+256 by omega,
        (per_mono_all (j:=22) per_23 j small) _,ih]
  have a := period 18 (by decide)
  have b := period 19 (by decide)
  change cell (18+d) (((18+d:Nat):Int)-18)=R 18 18 at a
  change cell (18+d) (((18+d:Nat):Int)-19)=R 19 18 at b
  rw [show ((18+d:Nat):Int)-18=(d:Int) by omega] at a
  rw [show ((18+d:Nat):Int)-19=(d:Int)-1 by omega] at b
  exact ⟨a.trans (by decide +kernel),b.trans (by decide +kernel)⟩

theorem ordered (d : Nat) (large : 256≤d) (phase : 256∣d) :
    cell (18+d) (-(d:Int))=true ∧ cell (18+d) (d:Int)=false := by
  have white := (east_white d phase).1
  have h := Rule30Submission.Pivot.asymmetry d large phase
  rw [white,Bool.xor_false] at h
  exact ⟨h,white⟩

/-- The eastern endpoint passes the first gate. At every later fastest inward
    sample it has no effect, including in the presence of a western intervention. -/
theorem eastern (d : Nat) (w e : Bool) (large : 256≤d) (phase : 256∣d) :
    xor (evol (probe d w e) 1 ((d:Int)-1)) (evol (probe d w false) 1 ((d:Int)-1))=e ∧
    ∀ s≥2, evol (probe d w e) s ((d:Int)-s)=evol (probe d w false) s ((d:Int)-s) := by
  have id (v : Field) (p : Int) : edit v p false=v := by funext x; simp [edit]
  simp only [probe,id]
  constructor
  · have h := left_step (edit (cell (18+d)) (-(d:Int)) w) (d:Int) e 0
    change xor _ _=(!(edit (cell (18+d)) (-(d:Int)) w ((d:Int)-1)) &&
      xor (edit (edit (cell (18+d)) (-(d:Int)) w) (d:Int) e ((d:Int)-0))
          (edit (cell (18+d)) (-(d:Int)) w ((d:Int)-0))) at h
    have cc : edit (cell (18+d)) (-(d:Int)) w ((d:Int)-1)=false := by
      simp [edit,show (d:Int)-1≠ -(d:Int) by omega,(east_white d phase).2]
    rw [cc,sub_zero] at h
    have base : ∀ (v : Field) (p : Int), xor (edit v p e p) (v p)=e := by
      intro v p
      simp [edit,Bool.xor_comm,Bool.xor_left_comm]
    rw [base] at h
    exact h
  · intro s hs
    exact blocked _ _ _ (close_east d w large phase) s hs

/-- At the first causal observation of the two endpoints, the whole four-entry
    intervention table depends on the western toggle alone. -/
theorem center (d : Nat) (w e : Bool) (large : 256≤d) (phase : 256∣d) :
    evol (probe d w e) d 0=xor (cell (18+d+d) 0) w := by
  have h := (eastern d w e large phase).2 d (by omega)
  rw [sub_self] at h
  have z : probe d w false=edit (cell (18+d)) (-(d:Int)) w := by funext x; simp [probe,edit]
  have r := right (cell (18+d)) (-(d:Int)) w d
  rw [neg_add_cancel,restart] at r
  exact h.trans (z ▸ r)

private theorem inner_cell (d s : Nat) (x : Int) (w e : Bool) (large : 256≤d) (phase : 256∣d)
    (lo : -(d:Int)<x-s) (hi : x+s≤d) (tip : x+s=d → 2≤s) :
    evol (probe d w e) s x=cell (18+d+s) x := by
  unfold probe
  by_cases edge : x+s=(d:Int)
  · rw [show x=(d:Int)-s by omega,blocked _ _ _ (close_east d w large phase) _ (tip edge),
      outside _ _ _ _ _ (by omega),restart]
  · rw [outside _ (d:Int) _ _ _ (by omega),outside _ _ _ _ _ (by omega),restart]

theorem inner_bonds (d s : Nat) (x : Int) (w e : Bool) (large : 256≤d) (phase : 256∣d)
    (cone : |x|≤s) (diamond : |x|+s<d) :
    Rule30Submission.Collision.bond (probe d w e) s x=Q (18+d+s) x := by
  have bounds := abs_le.mp cone
  have lt := (abs_lt.mp (show |x|<(d:Int)-s by omega))
  unfold Rule30Submission.Collision.bond Q
  rw [inner_cell d s x w e large phase (by omega) (by omega) (by omega),
    inner_cell d s (x+1) w e large phase (by omega) (by omega) (by omega)]

theorem strict (d s : Nat) (x : Int) (w e : Bool) (large : 256≤d) (phase : 256∣d)
    (inside : |x|+s<d) :
    evol (probe d w e) s x=cell (18+d+s) x := by
  obtain ⟨a,b⟩ := abs_lt.mp (show |x|<(d:Int)-s by omega)
  exact inner_cell _ _ _ _ _ large phase (by omega) (by omega) (by omega)

theorem inward_rows (d s : Nat) (w e : Bool) (large : 256≤d) (phase : 256∣d)
    (later : 2≤s) (apart : s<d) :
    evol (probe d w e) s ((d:Int)-s)=cell (18+d+s) ((d:Int)-s) ∧
    evol (probe d w e) s (-(d:Int)+s)=xor (cell (18+d+s) (-(d:Int)+s)) w := by
  constructor
  · apply inner_cell _ _ _ _ _ large phase <;> omega
  · unfold probe
    rw [outside _ (d:Int) _ _ _ (by omega),right,restart]

end Rule30Submission.Order
