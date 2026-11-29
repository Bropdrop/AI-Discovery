import R015
import Ruliology.CellularAutomata.Rule30RightPeriods

namespace Rule30Submission.Rigidity
open Ruliology.CellularAutomata Rule30Jen Rule30Diagonals Rule30RightPeriods
open Rule30Submission.Eliminate Rule30Submission.Cuts

-- The initial white run realizes the upper bound, by R_lt and R_half.
theorem black_in_window (n t : Nat) : ∃ k ≤ (n+1)/2, R n (t+k)=true := by
  induction n using Nat.strong_induction_on generalizing t with
  | h n ih =>
    cases n with
    | zero => exact ⟨0,by decide,R_zero _⟩
    | succ n =>
      cases n with
      | zero =>
        cases e : R 1 t with
        | true => exact ⟨0,by decide,by simpa using e⟩
        | false => exact ⟨1,by decide,by rw [R_one_succ,e]; rfl⟩
      | succ n =>
        obtain ⟨k,hk,black⟩ := ih n (by omega) t
        cases e : R (n+2) (t+k) with
        | true => exact ⟨k,by omega,e⟩
        | false =>
          refine ⟨k+1,by omega,?_⟩
          rw [← Nat.add_assoc,R_step,e,black,Bool.or_true]; rfl

def clock (B : Nat) := (B+1)*2^(2*B)
def horizon (B : Nat) := clock B+B

private theorem clock_large (B : Nat) : B ≤ clock B := by
  unfold clock
  have h := Nat.two_pow_pos (2*B)
  have := Nat.mul_le_mul_left (B+1) (show 1 ≤ 2^(2*B) by omega)
  omega

private theorem at_clock (B n k : Nat) (hn : n ≤ 2*B) :
    R n (clock B+k)=R n k := by
  simpa only [clock,Nat.add_comm k] using
    ((per_R_periodic n).pow_mono hn).mul (B+1) k

-- Discrepancy on every in-packet moving ray, with a shared sampling window.
theorem ray_separation (A B : Nat) (gap : A+2 ≤ B) (r : Int)
    (lo : -(B:Int) ≤ r) (hi : r ≤ (B:Int)) :
    ∃ s ≤ horizon B, packet (A+s) (B+s) (r+s)=true := by
  let n := ((B:Int)-r).toNat
  have hn : (n:Int)=(B:Int)-r := by dsimp [n]; omega
  have depth : n ≤ 2*B := by omega
  have large := clock_large B
  let S := clock B - B
  have start : B+S=clock B := by dsimp [S]; omega
  have older (k : Nat) : cell (B+(S+k)) (r+(S+k:Nat))=R n k := by
    rw [← at_clock B n k depth]
    unfold R
    rw [show B+(S+k)=clock B+k by omega]
    congr 1
    omega
  by_cases inside : r ≤ (A:Int)
  · let h := ((A:Int)-r).toNat
    have hh : (h:Int)=(A:Int)-r := by dsimp [h]; omega
    obtain ⟨k,hk,black⟩ := black_in_window h (A+S)
    have young : cell (A+(S+k)) (r+(S+k:Nat))=true := by
      unfold R at black
      rw [show A+S+k=A+(S+k) by omega] at black
      convert black using 2; omega
    refine ⟨S+k,by unfold horizon; omega,?_⟩
    rw [packet,young,older,R_lt (show 2*k<n by omega)]; rfl
  · let k := (n+1)/2
    have black : R n k=true := by
      by_cases hn0 : n=0
      · rw [hn0]; exact R_zero _
      · exact R_half (j:=n) (by omega)
    refine ⟨S+k,by dsimp [k,horizon]; omega,?_⟩
    rw [packet,older,black,cell_eq_false_of_gt (A+(S+k)) _ (by omega)]; rfl

private theorem no_front (c r : Gate) (z : Field) (q : Int)
    (support : ∀ x, q<x → z x=false) (s : Nat) (x : Int)
    (hx : q+s<x) : run c r z s x=false := by
  induction s generalizing x with
  | zero => exact support x (by omega)
  | succ s ih =>
    simp only [run,ih (x-1) (by omega),ih x (by omega),ih (x+1) (by omega)]
    simp [mix]

private theorem on_front (c r : Gate) (z : Field) (q : Int)
    (support : ∀ x, q<x → z x=false) (s : Nat) : run c r z s (q+s)=z q := by
  induction s with
  | zero => simp [run]
  | succ s ih =>
    simp only [run, no_front c r z q support s _ (by omega : q+(s:Int)<q+((s+1:Nat):Int)),
      no_front c r z q support s _ (by omega : q+(s:Int)<q+((s+1:Nat):Int)+1),
      show q+((s+1:Nat):Int)-1=q+s by omega, ih]
    simp [mix]

-- A pivot independent of the trial: all entries west of q vanish and q reads one.
theorem bond_pivot (A B : Nat) (gap : A+2≤B) (q : Int)
    (lo : -(B:Int)≤q) (hi : q<(B:Int)) :
    ∃ s ≤ horizon B, ∀ z : Field, (∀ x, q<x → z x=false) →
      wedge A B s (q+s) z=z q := by
  obtain ⟨s,hs,hit⟩ := ray_separation A B gap (q+1) (by omega) (by omega)
  refine ⟨s,hs,?_⟩
  intro z support
  unfold wedge transport
  rw [show q+(s:Int)+1=q+1+s by omega, hit, on_front _ _ _ _ support s,
    no_front _ _ _ _ support s (q+1+s) (by omega)]
  simp

private theorem add_run (c r : Gate) (z v : Field) (t : Nat) (p : Int) :
    run c r (fun x => xor (z x) (v x)) t p=xor (run c r z t p) (run c r v t p) := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    simp only [run,ih]
    generalize c t p=a; generalize r t p=b
    cases a <;> cases b <;> simp [mix, Bool.xor_left_comm,Bool.xor_comm]

private theorem add_wedge (A B s : Nat) (p : Int) (z v : Field) :
    wedge A B s p (fun x => xor (z x) (v x))=
      xor (wedge A B s p z) (wedge A B s p v) := by
  simp only [wedge,transport,add_run]
  generalize packet (A+s) (B+s) (p+1)=a; generalize packet (A+s) (B+s) p=b
  cases a <;> cases b <;> simp [Bool.xor_left_comm,Bool.xor_comm]

def bounded (B : Nat) (z : Field) := ∀ x, x < -(B:Int) ∨ (B:Int)<x → z x=false
def bondSilent (A B : Nat) (z : Field) := ∀ s ≤ horizon B, ∀ p, wedge A B s p z=false

private theorem east_pin (A B : Nat) (gap : A+2≤B) : packet A B B=true := by
  simp only [packet,cell_eq_false_of_gt A (B:Int) (by omega),Bool.false_xor]
  simpa [R] using R_zero B

private theorem packet_bounded (A B : Nat) (gap : A+2≤B) : bounded B (packet A B) := by
  intro x hx
  rcases hx with h|h
  · rw [packet,cell_eq_false_of_lt A x (by omega),cell_eq_false_of_lt B x h]; rfl
  · rw [packet,cell_eq_false_of_gt A x (by omega),cell_eq_false_of_gt B x h]; rfl

private theorem descend (A B : Nat) (gap : A+2≤B) (z : Field)
    (hb : bounded B z) (silent : bondSilent A B z) (edge : z B=false) :
    ∀ x, z x=false := by
  have tail (k : Nat) : ∀ x : Int, (B:Int)-k≤x → z x=false := by
    induction k with
    | zero =>
      intro x hx
      by_cases e : x=(B:Int)
      · simpa [e] using edge
      · exact hb x (Or.inr (by omega))
    | succ k ih =>
      intro x hx
      by_cases h : (B:Int)-k≤x
      · exact ih x h
      by_cases low : x < -(B:Int)
      · exact hb x (Or.inl low)
      obtain ⟨s,hs,pivot⟩ := bond_pivot A B gap x (by omega) (by omega)
      rw [← pivot z (fun y hy => ih y (by omega))]
      exact silent s hs _
  intro x
  exact tail (((B:Int)-x).toNat) x (by omega)

-- All baseline-pulled spatial bonds, on the entire original packet interval.
theorem exact_kernel (A B : Nat) (gap : A+2≤B) (z : Field) (hb : bounded B z) :
    bondSilent A B z ↔ z=(fun _ => false) ∨ z=packet A B := by
  constructor
  · intro h
    cases e : z B with
    | false => exact Or.inl (funext (descend A B gap z hb h e))
    | true =>
      right
      let v : Field := fun x => xor (z x) (packet A B x)
      have hv : bounded B v := by
        intro x hx; simp [v,hb x hx,packet_bounded A B gap x hx]
      have hs : bondSilent A B v := by
        intro s hs p; simp only [v,add_wedge,h s hs p,physical_zero]; rfl
      have same := descend A B gap v hv hs (by simp [v,e,east_pin A B gap])
      funext x
      have := same x
      simpa [v] using this
  · rintro (rfl|rfl)
    · intro s hs p
      have zero (x : Int) := no_front (mid A) (right B) (fun _ => false)
        (x-(s:Int)-1) (fun _ _ => rfl) s x (by omega)
      simp [wedge,transport,zero]
    · exact fun s _ p => physical_zero A B s p

-- Additive negative control at the same admissible exponents (1,3).
-- Use the actual singleton and an infinite-time proof of silence.
private def openGate : Gate := fun _ _ => true
def row150 := run openGate openGate (pulse 0)

private theorem mirror150 (t : Nat) (p : Int) : row150 t (-p)=row150 t p := by
  induction t generalizing p with
  | zero => simp [row150,run,pulse]
  | succ t ih =>
    change mix true true (row150 t (-p-1)) (row150 t (-p)) (row150 t (-p+1)) =
      mix true true (row150 t (p-1)) (row150 t p) (row150 t (p+1))
    rw [show -p-1= -(p+1) by omega,show -p+1= -(p-1) by omega,ih,ih,ih]
    simp [mix,Bool.xor_left_comm,Bool.xor_comm]

theorem center150 (t : Nat) : row150 t 0=true := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change mix true true (row150 t (-1)) (row150 t 0) (row150 t 1)=true
    rw [mirror150 t 1,ih]; cases row150 t 1 <;> rfl

private def hit150 (k : Fin 19) (s : Nat) :=
  let p : Int := (k.val:Int)-9+s
  xor (row150 (3+s) p) (row150 (9+s) p)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem all_rays150 : ∀ k : Fin 19,
    hit150 k 0=true ∨ hit150 k 1=true ∨ hit150 k 2=true := by decide +kernel

end Rule30Submission.Rigidity
