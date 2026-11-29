import R023

namespace Rule30Submission.Block
open Ruliology.CellularAutomata Rule30Jen Rule30Diagonals
open Rule30Submission.SourceMemory Rule30Submission.Filter Rule30Submission.Blocks Rule30Submission.Ray

-- The total response to all genuine emissions except the moving western edge,
-- observed one site inside the starting edge after a dyadic block.
def inward (A p : Nat) : Bool := rest A p (1-(A:Int))

private theorem dyadic (k : Nat) (z : Field) (x : Int) :
    run z (2^k) x = three (z (x-(2^k:Nat))) (z x) (z (x+(2^k:Nat))) := by
  let y : Field := fun j => z (x+j)
  have translate (n : Nat) (j : Int) : run y n j=run z n (x+j) := by
    induction n generalizing j with
    | zero => rfl
    | succ n ih =>
      simp only [run,L,ih]; rw [←Int.add_sub_assoc,Int.add_assoc]
  have e := congrFun (decimation y k 1) 0
  change three (y ((2^k:Nat)*(-1))) (y ((2^k:Nat)*0)) (y ((2^k:Nat)*1)) =
    run y (1*2^k) ((2^k:Nat)*0) at e
  simpa [y,translate,sub_eq_add_neg] using e.symm

theorem collapse (A k : Nat) (ha : 0<A) (hp : 1<2^k) :
    inward A (2^k) = xor (D (2^k+1) (A+2^k)) (D (2^k+1) A) := by
  let p := 2^k
  let x : Int := 1-(A:Int)
  have e (z : Field) : run z p x=three (z (x-p)) (z x) (z (x+p)) := dyadic k z x
  have pos : (1:Int)<(p:Int) := by exact_mod_cast hp
  have off : cell A (x-p)=false := cell_eq_false_of_lt _ _ (by dsimp [x]; omega)
  have black : cell A x=true := by
    obtain ⟨b,rfl⟩ : ∃ b,A=b+1 := ⟨A-1,by omega⟩
    exact D_one b
  have c₁ : cell A (x+p)=D (p+1) A := by unfold D; congr 1; dsimp [x]; omega
  have c₂ : cell (A+p) x=D (p+1) (A+p) := by unfold D; congr 1; dsimp [x]; omega
  have ep : edge A p x=true := by
    rw [exact_field A p ha,add,e]
    have h : x-(p:Int)< -(A:Int) := by dsimp [x]; omega
    have j : ¬x< -(A:Int) := by dsimp [x]; omega
    have l : ¬x+(p:Int)< -(A:Int) := by dsimp [x]; omega
    have f : ¬x< -((A+p:Nat):Int) := by dsimp [x]; omega
    simp only [three,stepField,decide_eq_true h,decide_eq_false j,decide_eq_false l,decide_eq_false f]
    rfl
  have eqn := congrFun (duhamel A p) x
  change cell (A+p) x=xor (run (cell A) p x) (net A p x) at eqn
  rw [c₂,e,off,black,c₁] at eqn
  change xor (net A p x) (edge A p x)=xor (D (p+1) (A+p)) (D (p+1) A)
  rw [ep,eqn]
  simp [three,Bool.xor_left_comm,Bool.xor_comm]

-- Genuine quadratic forcing restricted to west depths 1 through w.
def strip (A w : Nat) : Nat → Field
  | 0 => fun _ => false
  | n+1 => fun x => xor (L (strip A w n) x)
      (if -((A+n:Nat):Int)<x ∧ x≤(w:Int)-(A+n:Nat) then Q (A+n) x else false)

private theorem cone (A w n : Nat) (x : Int) (lo : x≤(w:Int)-(A+n:Nat)+1) :
    strip A w n x = rest A n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [strip,rest_step]
    simp only [L,ih (x-1) (by omega),ih x (by omega),ih (x+1) (by omega)]
    by_cases e : x= -((A+n:Nat):Int)
    · subst x; simp
    by_cases h : x< -((A+n:Nat):Int)
    · have q : Q (A+n) x=false := by
        rw [Q,cell_eq_false_of_lt _ _ h,Bool.false_and]
      rw [q]; simp
    · have a : -((A+n:Nat):Int)<x ∧ x≤(w:Int)-(A+n:Nat) := by omega
      rw [ite_eq_left a,ite_eq_right e]

theorem strip_collapse (A k : Nat) (ha : 0<A) (hp : 1<2^k) :
    strip A (2^k) (2^k) (1-(A:Int)) =
      xor (D (2^k+1) (A+2^k)) (D (2^k+1) A) := by
  rw [cone _ _ _ _ (by omega)]
  exact collapse A k ha hp

-- Sum successive decision bits, advancing the observation with the starting edge.
def scan (A p : Nat) : Nat → Bool
  | 0 => false
  | n+1 => xor (scan A p n) (inward (A+n*p) p)

theorem scan_endpoints (A k m : Nat) (ha : 0<A) (hp : 1<2^k) :
    scan A (2^k) m = xor (D (2^k+1) (A+m*2^k)) (D (2^k+1) A) := by
  induction m with
  | zero => simp [scan]
  | succ n ih =>
    rw [scan,ih,collapse _ _ (by omega) hp,Nat.succ_mul,Nat.add_assoc]
    simp [Bool.xor_comm,Bool.xor_left_comm]

end Rule30Submission.Block
