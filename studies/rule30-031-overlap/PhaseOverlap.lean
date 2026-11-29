import AncestralSymmetric
import Ruliology.CellularAutomata.Rule30Window

namespace Rule30Submission.PhaseOverlap
open Ruliology.CellularAutomata Rule30Jen Rule30Diagonals Rule30RightPeriods
open Rule30Submission.SourceMemory Rule30Submission.AncestralTest Rule30Submission.AncestralSymmetric

private def packed (t : Nat) (x : Int) := if x< -(t:Int) then false else
  (Rule30Window.row t t).testBit ((t:Int)+x).toNat

private theorem packed_eq (t : Nat) (x : Int) : packed t x=cell t x := by
  unfold packed
  split
  · exact (cell_eq_false_of_lt t x (by assumption)).symm
  · rw [Rule30Window.row_testBit t t le_rfl]
    congr 1; omega

private theorem strip (n : Nat) : ∀ j≤5,
    D j (6+n+8)=D j (6+n) ∧ R j (6+n+8)=R j (6+n) := by
  induction n with
  | zero =>
    intro j small; simp only [D,R,←packed_eq]; interval_cases j <;> decide +kernel
  | succ n ih =>
    intro j small
    rw [show 6+(n+1)+8=6+n+8+1 by omega,show 6+(n+1)=6+n+1 by omega]
    rcases j with _|j
    · simp [D_zero,R_zero]
    rcases j with _|j
    · rw [D_one (6+n+8),D_one (6+n),R_one_succ (6+n+8),R_one_succ (6+n),(ih 1 (by omega)).2]; exact ⟨rfl,rfl⟩
    · rw [D_step j (6+n+8),D_step j (6+n),R_step j (6+n+8),R_step j (6+n)]
      rw [(ih j (by omega)).1,(ih (j+1) (by omega)).1,(ih (j+2) small).1,
        (ih j (by omega)).2,(ih (j+1) (by omega)).2,(ih (j+2) small).2]
      exact ⟨rfl,rfl⟩

private def reflected (s : Nat) (h : Int) := xor (Q s (h-s)) (Q s (s-h))

private theorem outside (t : Nat) (x : Int) (h : x< -(t:Int) ∨ (t:Int)≤x) : Q t x=false := by
  rcases h with w|e
  · rw [Q,cell_eq_false_of_lt t x w,Bool.false_and]
  · rw [Q,cell_eq_false_of_gt t (x+1) (by omega),Bool.and_false]

private theorem reflected_shift (s : Nat) (h : Int) (late_ : 6≤s) (small : h≤4) :
    reflected (s+8) h=reflected s h := by
  have clock (j : Nat) (hj : j≤5) : D j (s+8)=D j s ∧ R j (s+8)=R j s := by
    have v:=strip (s-6) j hj
    rwa [show 6+(s-6)=s by omega] at v
  by_cases neg : h<0
  · simp only [reflected,outside (s+8) (h-(s+8:Nat)) (Or.inl (by omega)),
      outside (s+8) ((s+8:Nat)-h) (Or.inr (by omega)),outside s (h-s) (Or.inl (by omega)),
      outside s (s-h) (Or.inr (by omega))]
  · obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0≤h)
    have west (t : Nat) : Q t ((j:Int)-t)=(D j t && D (j+1) t) := by
      simp only [Q,D,show (j:Int)-t+1=(j+1:Nat)-t by omega]
    simp only [reflected,west,(clock j (by omega)).1,(clock (j+1) (by omega)).1]
    rcases j with _|j
    · simp only [Int.ofNat_zero,sub_zero,outside (s+8) _ (Or.inr le_rfl),outside s _ (Or.inr le_rfl)]
    · have east (t : Nat) : Q t ((t:Int)-(j+1:Nat))=(R (j+1) t && R j t) := by
        simp only [Q,R,show (t:Int)-(j+1:Nat)+1=t-j by omega]
      rw [east,east,(clock (j+1) (by omega)).2,(clock j (by omega)).2]

private def outerBit (s n : Nat) := shell (balanced Q s) (s+n)

/-- Two ticks apart at diagonal depths 4-n and -n give the entire exterior
    shell. This decomposition keeps both time phases on the same spatial sites. -/
private theorem outer_formula (s n : Nat) : outerBit s n =
    xor (xor (reflected (s+4) (4-(n:Int))) (reflected (s+2) (4-(n:Int))))
      (xor (reflected s (-(n:Int))) (reflected (s+2) (-(n:Int)))) := by
  simp only [outerBit,shell,balanced,reflected]
  push_cast
  ring_nf
  simp only [Bool.xor_left_comm,Bool.xor_comm,Bool.xor_assoc]

private theorem eight (s n : Nat) (late_ : 6≤s) : outerBit (s+8) n=outerBit s n := by
  rw [outer_formula,outer_formula,show s+8+4=s+4+8 by omega,show s+8+2=s+2+8 by omega,
      reflected_shift (s+4) _ (by omega) (by omega),reflected_shift (s+2) _ (by omega) (by omega),
      reflected_shift s _ late_ (by omega),reflected_shift (s+2) _ (by omega) (by omega)]

private theorem start (a k n : Nat) (late_ : 6≤a) : outerBit (a+8*k) n=outerBit a n := by
  induction k with
  | zero => rfl
  | succ k ih => rw [show a+8*(k+1)=a+8*k+8 by omega,eight _ _ (by omega),ih]

private theorem table (n : Nat) (near : n≤4) :
    outerBit 6 n=decide (n=0) ∧ (0<n → outerBit 7 n=decide (n=1)) := by
  simp only [outerBit,shell,balanced,Q,←packed_eq]
  interval_cases n <;> decide +kernel

private theorem boxed (t : Nat) (x : Int) (out : x< -((t+4:Nat):Int) ∨ (t+4:Nat)<x) :
    balanced Q t x=false := by
  rw [balanced,outside _ _ (by omega),outside _ _ (by omega),outside _ _ (by omega),outside _ _ (by omega)]
  rfl

private theorem difference (P t : Nat) (x : Int) :
    balanced (lagged P) t x=xor (balanced Q (t+P) x) (balanced Q t x) := by
  simp only [balanced,lagged,show t+4+P=t+P+4 by omega,show t+2+P=t+P+2 by omega]
  simp only [Bool.xor_left_comm,Bool.xor_comm,Bool.xor_assoc]

private theorem lag_shell (P t n : Nat) (wide : 5≤P) :
    shell (balanced (lagged P) t) (t+P+n)=outerBit (t+P) n := by
  simp only [outerBit,shell,difference,boxed t (-((t+P+n:Nat):Int)) (Or.inl (by omega)),
    boxed t ((t+P+n:Nat):Int) (Or.inr (by omega)),Bool.xor_false]

private theorem table_all (a k n : Nat) (b : a=6 ∨ a=7) (hd : 6≤a) (side : a=7 → 0<n) :
    outerBit (a+8*k) n=decide (n=a-6) := by
  rw [start a k n hd]
  by_cases near : n≤4
  · obtain ⟨e,o⟩:=table n near
    rcases b with rfl|rfl
    · exact e
    · exact o (side rfl)
  · simp only [outerBit,shell,boxed a (-((a+n:Nat):Int)) (Or.inl (by omega)),boxed a ((a+n:Nat):Int) (Or.inr (by omega)),
      Bool.false_xor,decide_eq_false (by omega : n≠a-6)]

/-- Two consecutive actual source comparisons of opposite temporal parity,
    with exact distinct outer shells. -/
theorem pivots (P t k : Nat) (wide : 5≤P) (phase : t+P=6+8*k) :
    Outer (balanced (lagged P) t) (t+P) ∧
    Outer (balanced (lagged P) (t+1)) (t+P+2) := by
  have e (n : Nat) : shell (balanced (lagged P) t) (t+P+n)=decide (n=0) := by
    rw [lag_shell _ _ _ wide,phase]; exact table_all 6 k n (Or.inl rfl) (by decide) (by omega)
  have o (n : Nat) (hn : 0<n) : shell (balanced (lagged P) (t+1)) (t+1+P+n)=decide (n=1) := by
    rw [lag_shell _ _ _ wide,show t+1+P=7+8*k by omega]
    exact table_all 7 k n (Or.inr rfl) (by decide) (fun _=>hn)
  refine ⟨⟨e 0,?_⟩,⟨?_,?_⟩⟩
  · intro j hj
    have a:=e (j-(t+P))
    rwa [show t+P+(j-(t+P))=j by omega,decide_eq_false (by omega : j-(t+P)≠0)] at a
  · simpa only [show t+1+P+1=t+P+2 by omega,decide_true] using o 1 (by decide)
  · intro j hj
    have a:=o (j-(t+1+P)) (by omega)
    rwa [show t+1+P+(j-(t+1+P))=j by omega,decide_eq_false (by omega : j-(t+1+P)≠1)] at a


private theorem plus_shell (u v : Field) (k : Nat) : shell (add u v) k=xor (shell u k) (shell v k) := by
  simp [shell,add,Bool.xor_left_comm,Bool.xor_comm]

private theorem radius (u : Field) (k : Nat) : shell (L u) (k+1)=
    xor (shell u (k+2)) (xor (shell u (k+1)) (shell u k)) := by
  simp only [shell,L,three,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  simp only [show -((k:Int)+1)-1= -((k:Int)+2) by ring,
    show -((k:Int)+1)+1= -(k:Int) by ring,show (k:Int)+1-1=k by omega,
    show (k:Int)+1+1=k+2 by omega]
  simp only [Bool.xor_left_comm,Bool.xor_comm,Bool.xor_assoc]

private theorem move_outer (u : Field) (k : Nat) (h : Outer u k) : Outer (L u) (k+1) := by
  constructor
  · rw [radius,h.2 _ (by omega),h.2 _ (by omega),h.1]; rfl
  · intro j hj
    obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
    rw [radius,h.2 _ (by omega),h.2 _ (by omega),h.2 _ (by omega)]; rfl

private theorem forward (a : Field) (n : Nat) (x : Int) :
    run (L a) n x=run a (n+1) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [run,L,three,ih]

private theorem run_add (a b : Field) (n : Nat) (x : Int) :
    run (add a b) n x=xor (run a n x) (run b n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [run,L,three,ih,Bool.xor_left_comm,Bool.xor_comm]

/-- Rank two modulo eventually periodic sequences, with co-terminal sampling:
    the earlier frozen field evolves one additional tick. -/
theorem independent (P t k : Nat) (wide : 5≤P) (phase : t+P=6+8*k) :
    let A:=fun n=>run (balanced (lagged P) t) (n+1) 0
    let B:=fun n=>run (balanced (lagged P) (t+1)) n 0
    ¬EventuallyPeriodic A ∧ ¬EventuallyPeriodic B ∧ ¬EventuallyPeriodic (fun n=>xor (A n) (B n)) := by
  obtain ⟨a,b⟩:=pivots P t k wide phase
  have first:=move_outer _ _ a
  have combined : Outer (add (L (balanced (lagged P) t)) (balanced (lagged P) (t+1))) (t+P+2) := by
    constructor
    · rw [plus_shell,first.2 _ (by omega),b.1]; rfl
    · intro j h; rw [plus_shell,first.2 _ (by omega),b.2 _ h]; rfl
  refine ⟨?_,asymmetric_trace _ _ b,?_⟩
  · simpa only [forward] using asymmetric_trace _ _ first
  · simpa only [run_add,forward] using asymmetric_trace _ _ combined

/-- The two adjacent source signals cannot both be tracked up to periodic
    remainders by one common stream, which may itself be arbitrary. -/
theorem no_shared_correction (P t k : Nat) (wide : 5≤P) (phase : t+P=6+8*k) (g : Nat→Bool) :
    ¬(EventuallyPeriodic (fun n=>xor (run (balanced (lagged P) t) (n+1) 0) (g n)) ∧
       EventuallyPeriodic (fun n=>xor (run (balanced (lagged P) (t+1)) n 0) (g n))) := by
  rintro ⟨a,b⟩
  obtain ⟨T,p,pos,even_,odd_⟩:=Rule30Jen.common_period a b
  apply (independent P t k wide phase).2.2
  refine ⟨T,p,pos,?_⟩
  intro n late_
  have h:=even_ n late_
  have j:=odd_ n late_
  exact (by decide : ∀ a b c d e f : Bool, xor a c=xor d f → xor b c=xor e f →
    xor a b=xor d e) _ _ _ _ _ _ h j

end Rule30Submission.PhaseOverlap
