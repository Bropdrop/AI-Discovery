import TileBoundary
import Ruliology.CellularAutomata.Rule30RightPeriods

namespace Rule30Submission.TileEdge
open Ruliology.CellularAutomata Rule30Jen Rule30Diagonals Rule30RightPeriods
open Rule30Submission.Sieve Rule30Submission.TileTransfer Rule30Submission.MovingEval
open Rule30Submission.TileBoundary

def view (T h : Nat) := grid T false ((T:Int)-h)
def first (r T h : Nat) := (summary r (view T h) 0 0).2

private theorem far (T h s : Nat) (x : Int) (off : (s:Int)+h<x) :
    view T h s x=0 := by
  simp only [view,grid,pos,Bool.false_eq_true,ite_false]
  rw [cell_eq_false_of_gt _ _ (by omega)]; rfl

private theorem edge_bit (T h : Nat) : view T h 0 0=bit (R h T) := by simp [view,grid,pos,R]

private theorem history_eq (r : Nat) (u v : Grid) (t t' : Nat) (x x' : Int)
    (eqv : ∀ k, k<2^r → u (t+k) x=v (t'+k) x') :
    run r u t x=run r v t' x' ∧ margin r u t x=margin r v t' x' := by
  induction r generalizing t t' with
  | zero => simpa [run,margin] using eqv 0 (by decide)
  | succ r ih =>
    have p := Nat.two_pow_pos r
    have eq2 : 2^(r+1)=2^r+2^r := by rw [Nat.pow_succ]; omega
    have a := ih t t' (fun k hk => eqv k (by omega))
    have b := ih (t+2^r) (t'+2^r) (fun k hk => by
      simpa only [Nat.add_assoc] using eqv (2^r+k) (by omega))
    have c := eqv 0 (by omega); simp only [Nat.add_zero] at c
    simp only [run,margin,a.1,a.2,b.1,b.2,c,and_self]

private theorem history_zero (r : Nat) (u : Grid) (t : Nat) (x : Int)
    (eqv : ∀ k, k<2^r → u (t+k) x=0) : run r u t x=0 ∧ margin r u t x=0 := by
  have a := history_eq r u (fun _ _=>0) t 0 x 0 eqv
  have z (r t : Nat) : run r (fun _ _=>0) t 0=0 ∧ margin r (fun _ _=>0) t 0=0 := by
    induction r generalizing t with
    | zero => exact ⟨rfl,rfl⟩
    | succ r ih => simp [run,margin,(ih t).1,(ih t).2,(ih (t+2^r)).1,(ih (t+2^r)).2]
  exact ⟨a.1.trans (z r 0).1,a.2.trans (z r 0).2⟩

/-- The outer coordinates of the first half miss the singleton support.
    The second half is exactly the preceding-scale facing lane, started later. -/
theorem double (r T h : Nat) (shallow : h<2^r) (clock : h≤r) :
    first (r+1) T h=first r (T+2^r) h := by
  let p := 2^r
  have p0 : 0<p := Nat.two_pow_pos r
  change h<p at shallow
  have z1 := history_zero r (view T h) 0 ((p:Int)+p-1) (fun k hk => far _ _ _ _ (by dsimp only [p] at *; omega))
  have z2 := history_zero r (view T h) 0 ((p:Int)+p) (fun k hk => far _ _ _ _ (by dsimp only [p] at *; omega))
  have z3 := far T h 0 ((p:Int)+p) (by omega)
  have shifted (k : Nat) (x : Int) : view T h (p+k) ((p:Int)+x)=view (T+p) h k x := by
    simp only [view,grid,pos,Bool.false_eq_true,ite_false]
    congr 2 <;> omega
  have e1 := history_eq r (view T h) (view (T+p) h) p 0 ((p:Int)+p-1) ((p:Int)-1)
    (fun k _ => by simpa only [Nat.zero_add,show (p:Int)+(p-1)=p+p-1 by omega] using shifted k ((p:Int)-1))
  have e2 := history_eq r (view T h) (view (T+p) h) p 0 ((p:Int)+p) (p:Int)
    (fun k _ => by simpa only [Nat.zero_add] using shifted k (p:Int))
  have start : view T h 0 0=view (T+p) h 0 0 := by
    rw [edge_bit,edge_bit,(per_mono_le clock (per_R_periodic r)) T]
  dsimp only [first,summary]
  rw [show 2^(r+1)=p+p by dsimp [p]; rw [Nat.pow_succ]; omega]
  simp only [Nat.cast_add,zero_add,run,margin,z1.1,z2.2,z3,start]
  change _ + run r (view T h) p ((p:Int)+p-1) + margin r (view T h) p ((p:Int)+p) = _
  rw [e1.1,e2.2]

/-- For every shallow edge depth whose true diagonal clock divides the tile
    width, the two actual facing bits cancel exactly. -/
theorem equal (r T h : Nat) (shallow : h<2^r) (clock : h≤r) :
    let g := genuine T false ((T:Int)-h)
    (tile g r (0,0)).2=(tile g r (1,0)).1 := by
  have e := actual_neighbors T false ((T:Int)-h) r 0 0
  dsimp only at e ⊢
  simp only [Nat.cast_zero,mul_zero,zero_add] at e
  have z₁:=far T h 0 (2^r:Nat) (by omega)
  have z₂:=far T h 0 ((2^r:Nat)+(2^r:Nat):Int) (by omega)
  have e₀ : view T h (2^r) (2^r:Nat)=bit (R h (T+2^r)) := by
    simp only [view,grid,pos,Bool.false_eq_true,ite_false,R]
    congr 2; omega
  change _ + _ = view T h 0 0 + view T h 0 (2^r:Nat) +
    view T h (2^r) (2^r:Nat) + view T h 0 ((2^r:Nat)+(2^r:Nat):Int) at e
  rw [edge_bit,z₁,z₂,e₀,(per_mono_le clock (per_R_periodic r)) T] at e
  simp only [add_zero,CharTwo.add_self_eq_zero] at e
  exact (by decide : ∀ a b : F, a+b=0 → a=b) _ _ e

private theorem sample_phase (T m s : Nat) (x : Int) (hs : (s:Int)≤x) :
    view (T+m*8) 3 s x=view T 3 s x := by
  simp only [view,grid,pos,Bool.false_eq_true,ite_false]
  congr 1
  by_cases inside : x≤3+(s:Int)
  · let j := (3+(s:Int)-x).toNat
    have exactj : (j:Int)=3+(s:Int)-x := by dsimp [j]; omega
    have room : j≤3 := by omega
    have phase := (per_mono_le room (per_R_periodic 3)).mul m (T+s)
    change cell (T+s+m*8) ((T+s+m*8:Nat)- (j:Int))=cell (T+s) ((T+s:Nat)-(j:Int)) at phase
    convert phase using 2 <;> push_cast <;> omega
  · rw [cell_eq_false_of_gt _ _ (by push_cast; omega),cell_eq_false_of_gt _ _ (by push_cast; omega)]

private theorem reduce_base (T m : Nat) : first 3 (T+m*8) 3=first 3 T 3 := by
  simp only [first,summary,run,margin]
  repeat rw [sample_phase T m _ _ (by norm_num)]

theorem base (T : Nat) : first 3 T 3=1 := by
  have reduction : first 3 T 3=first 3 (T%8) 3 := by
    rw [←reduce_base (T%8) (T/8)]
    congr 2; omega
  rw [reduction]
  let fast : Nat → Grid := fun z s x =>
    let a := z+s
    let p : Int := (z:Int)-3+x
    bit (if p < -(a:Int) then false else (Rule30Window.row a a).testBit (p+a).toNat)
  have packed (z : Nat) : view z 3=fast z := by
    funext s x
    dsimp [view,grid,pos,fast]
    split
    · rename_i h
      rw [cell_eq_false_of_lt _ _ h]
    · rename_i h
      rw [Rule30Window.row_testBit _ _ (Nat.le_refl _),Int.toNat_of_nonneg (by omega)]
      congr 1; congr 1; omega
  have finite : ∀ z : Fin 8, (summary 3 (fast z) 0 0).2=1 := by
    dsimp only [fast]
    decide +kernel
  unfold first
  rw [packed]
  exact finite ⟨T%8,by omega⟩

/-- Both facing lanes are one at depth three, for every starting age and all
    scales of width at least eight. Thus infinitely many genuine nonzero lanes
    cancel in adjacent pairs. -/
theorem always_both (r T : Nat) (large : 3≤r) :
    let g := genuine T false ((T:Int)-3)
    (tile g r (0,0)).2=1 ∧ (tile g r (1,0)).1=1 := by
  have ind (k : Nat) : ∀ U, first (3+k) U 3=1 := by
    induction k with
    | zero => exact base
    | succ k ih =>
      intro U
      have sz : 3 < 2^(3+k) := by
        rw [pow_add]
        have p := Nat.two_pow_pos k
        norm_num
        omega
      rw [show 3+(k+1)=(3+k)+1 by omega,double _ _ _ sz (by omega)]
      exact ih _
  have one := ind (r-3) T
  rw [show 3+(r-3)=r by omega] at one
  have sz : 3 < 2^r := by
    have le : 2^3 ≤ 2^r := Nat.pow_le_pow_right (by decide) large
    omega
  have a : (tile (genuine T false ((T:Int)-3)) r (0,0)).2=1 := by
    rw [actual]
    simpa only [first,view,Nat.cast_ofNat,Nat.cast_zero,mul_zero] using one
  exact ⟨a,(equal r T 3 sz large).symm.trans a⟩

/-- For qualifying restarts A=d+18 and p≤d the entire exhibited pair lies
    strictly outside the restarted core, including at its latest emission age. -/
theorem outside_core (A T r s : Nat) (x : Int) (room : 2^r+3≤A)
    (elapsed : s<2^r) (site : (T:Int)-3≤x) : ¬ |x|≤((T+s:Nat):Int)-A := by
  rw [abs_le]; omega

end Rule30Submission.TileEdge
