import Ruliology.CellularAutomata.Rule30MaskedJen
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic

namespace Rule30Submission.ReservoirBranch
open Ruliology.CellularAutomata Rule30Jen Rule30MaskedJen

/-- The actual eastern row from spatial site 1 through site k, at age t. -/
def «prefix» (k t : Nat) (i : Fin k) := cell t ((i.val+1:Nat):Int)

/-- At a common center drive, a common eastern row of width K determines its
    eastern triangle: s ticks later the first K−s sites still coincide. -/
theorem triangle (A B K : Nat)
    (drive : ∀ s,cell (A+s) 0=cell (B+s) 0) (word : «prefix» K A=«prefix» K B) (s z : Nat)
    (room : z+s≤K) : cell (A+s) (z:Int)=cell (B+s) (z:Int) := by
  induction s generalizing z with
  | zero =>
    cases z with
    | zero => simpa using drive 0
    | succ z => simpa only [Nat.add_zero,«prefix»] using congrFun word ⟨z,by omega⟩
  | succ s ih =>
    cases z with
    | zero => simpa only [Nat.cast_zero] using drive (s+1)
    | succ z =>
      have l:=ih z (by omega)
      have c:=ih (z+1) (by omega)
      have r:=ih (z+2) (by omega)
      simp only [Nat.add_succ,cell,Nat.cast_succ,add_sub_cancel_right] at ⊢
      simp only [Nat.cast_succ] at c r
      exact congrArg₂ (fun p q=>rule p q (cell (A+s) ((z:Int)+1+1))) l c |>.trans
        (congrArg (rule (cell (B+s) (z:Int)) (cell (B+s) ((z:Int)+1))) r)

/-- At every prescribed phase N, agreement of a k-site eastern prefix
    cannot determine its P-site extension on this explicit finite window.
    No assumption on individual eastern-column periods is used. -/
theorem branch (k N P : Nat) (hk : 0<k) (pos : 0<P)
    (per : ∀ t≥N,cell (t+P) 0=cell t 0) :
    ∃ i j : Nat,i<j ∧ N+j*P≤2*(N+2^k*P) ∧
       «prefix» k (N+i*P)=«prefix» k (N+j*P) ∧
       «prefix» (k+P) (N+i*P)≠«prefix» (k+P) (N+j*P) := by
  let state (i : Fin (2^k+1)) := «prefix» k (N+i.val*P)
  obtain ⟨a,b,ne,w⟩ := Fintype.exists_ne_map_eq_of_card_lt state (by simp)
  obtain ⟨i,j,lt,cap,w⟩ : ∃ i j : Nat,i<j ∧ j≤2^k ∧
      «prefix» k (N+i*P)=«prefix» k (N+j*P) := by
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨a.val,b.val,h,by omega,w⟩
    · exact ⟨b.val,a.val,h,by omega,w.symm⟩
  let A:=N+i*P
  let B:=N+j*P
  have ltAB : A<B := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right lt pos) _
  have lim : B≤N+2^k*P := Nat.add_le_add_left (Nat.mul_le_mul_right _ cap) _
  have shift0 : A+(j-i)*P=B := by
    dsimp [A,B]
    rw [Nat.add_assoc,←Nat.add_mul,show i+(j-i)=j by omega]
  have drive (s : Nat) : cell (A+s) 0=cell (B+s) 0 := by
    have h:=periodic_mul (f:=fun t=>cell t 0) per (j-i) (A+s) (by dsimp [A]; omega)
    rw [show A+s+(j-i)*P=B+s by omega] at h
    exact h.symm
  by_contra blocked
  have widen (n : Nat) (fit : n*P≤B) (short : «prefix» k (A+n*P)=«prefix» k (B+n*P)) :
      «prefix» (k+P) (A+n*P)=«prefix» (k+P) (B+n*P) := by
    by_contra neq
    have x : N+(i+n)*P=A+n*P := by dsimp [A]; rw [Nat.add_mul,Nat.add_assoc]
    have y : N+(j+n)*P=B+n*P := by dsimp [B]; rw [Nat.add_mul,Nat.add_assoc]
    apply blocked
    refine ⟨i+n,j+n,by omega,by rw [y]; omega,?_,?_⟩ <;> rwa [x,y]
  have aligned (n s : Nat) : cell (A+n*P+s) 0=cell (B+n*P+s) 0 := by
    simpa only [Nat.add_assoc] using drive (n*P+s)
  have compare_ (n : Nat) (fit : n*P≤B) : «prefix» k (A+n*P)=«prefix» k (B+n*P) := by
    induction n with
    | zero => simpa only [Nat.zero_mul,Nat.add_zero] using w
    | succ n ih =>
      rw [Nat.succ_mul] at fit ⊢
      have wide:=widen n (by omega) (ih (by omega))
      funext h
      unfold «prefix»
      simpa only [Nat.add_assoc] using
        triangle (A+n*P) (B+n*P) (k+P) (aligned n) wide P (h.val+1) (by omega)
  apply window_jen ltAB (fun s _=>drive s)
  intro s hs
  let n:=s/P
  let e:=s%P
  have part : e+P*n=s := Nat.mod_add_div s P
  have decomp : n*P+e=s := by rw [Nat.mul_comm]; omega
  have es : e<P := Nat.mod_lt _ pos
  have fit : n*P≤B := by omega
  have wide:=widen n fit (compare_ n fit)
  have east:=triangle (A+n*P) (B+n*P) (k+P) (aligned n) wide e 1 (by omega)
  simp only [Nat.cast_one,Nat.add_assoc,decomp] at east
  simp only [orCol,Int.reduceAdd,drive s,east]

end Rule30Submission.ReservoirBranch
