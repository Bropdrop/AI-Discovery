import PhaseCover
import Ruliology.CellularAutomata.Rule30Realization

namespace Rule30Submission.WesternWitness
open Ruliology.CellularAutomata Rule30Jen Rule30Prize Rule30Realization
open Rule30Submission.PhaseCover

/-- Left-permutivity carries the unknown at the tip of a right-moving ray
bijectively. Everything strictly ahead of the ray agrees. -/
private theorem ray (x y : Int → Bool) (origin : Int)
    (front : ∀ j : Int, origin<j → x j=y j) (n : Nat) :
    (∀ j : Int, origin+(n:Int)<j → evol x n j=evol y n j) ∧
    (evol x n (origin+(n:Int)) = evol y n (origin+(n:Int)) ↔ x origin=y origin) := by
  induction n with
  | zero => simpa only [Nat.cast_zero,Int.add_zero,evol] using And.intro front (Iff.rfl : x origin=y origin ↔ _)
  | succ n ih =>
    let p := origin+(n:Int)
    have pos : origin+((n+1:Nat):Int)=p+1 := by dsimp [p];omega
    rw [pos]
    refine ⟨?_,?_⟩
    · intro j hj
      change rule (evol x n (j-1)) (evol x n j) (evol x n (j+1)) =
        rule (evol y n (j-1)) (evol y n j) (evol y n (j+1))
      rw [ih.1 _ (by dsimp [p] at hj;omega),ih.1 _ (by dsimp [p] at hj;omega),ih.1 _ (by dsimp [p] at hj;omega)]
    · change rule (evol x n (p+1-1)) (evol x n (p+1)) (evol x n (p+1+1)) =
        rule (evol y n (p+1-1)) (evol y n (p+1)) (evol y n (p+1+1)) ↔ _
      rw [show p+1-1=p by omega,ih.1 (p+1) (by dsimp [p];omega),ih.1 (p+1+1) (by dsimp [p];omega)]
      exact (by decide : ∀ a b c d : Bool, rule a c d=rule b c d ↔ a=b)
        _ _ _ _ |>.trans ih.2

/-- The first n equal observations determine all initial positions strictly
east of depth n, when both initial eastern halves agree. -/
private theorem invert (x y : Int → Bool) (east : ∀ j : Int, 0<j → x j=y j)
    (n : Nat) (obs : ∀ k<n, evol x k 0=evol y k 0) :
    ∀ j : Int, -(n:Int)<j → x j=y j := by
  induction n with
  | zero => simpa using east
  | succ n ih =>
    have nearer := ih (fun k hk => obs k (by omega))
    intro j hj
    by_cases h : -(n:Int)<j
    · exact nearer j h
    · have edge : j= -(n:Int) := by omega
      subst j
      apply (ray x y (-(n:Int)) nearer n).2.mp
      simpa using obs n (Nat.lt_succ_self n)

private theorem shifted (T n : Nat) (p : Int) :
    evol (cell T) n p=cell (T+n) p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    change rule (evol (cell T) n (p-1)) (evol (cell T) n p) (evol (cell T) n (p+1)) =
      rule (cell (T+n) (p-1)) (cell (T+n) p) (cell (T+n) (p+1))
    rw [ih,ih,ih]

/-- Western row reconstructed with the genuine east at the proposed onset
and the period word read from the first P genuine center samples. -/
def proposed (T P : Nat) := conf (cell T) (forecast T P)

/-- Finite-west control for the multiples argument. For every P and T the
actual east and the first P-1 western cells can coexist, in a genuine Rule 30
configuration, with perfect agreement at all positive multiples of P forever. -/
theorem finite_collar_all_multiples (T P : Nat) :
    (∀ j : Int, -(P:Int)<j → proposed T P j=cell T j) ∧
    (∀ n m : Nat, evol (proposed T P) (n+m*P) 0=evol (proposed T P) n 0) := by
  have real := realize (cell T) (forecast T P)
  constructor
  · apply invert _ _ (fun j hj => real.1 j (by omega)) P
    intro k hk
    rw [shifted]
    exact (real.2 k).trans (by simp [forecast,Nat.mod_eq_of_lt hk,center])
  · intro n m
    rw [show evol (proposed T P) (n+m*P) 0=forecast T P (n+m*P) from real.2 _,
      show evol (proposed T P) n 0=forecast T P n from real.2 _]
    simp [forecast,Nat.add_mod]

/-- Even the original singleton and its spacetime east of an expanding causal
front admit a genuine Rule 30 completion with every multiple of P silent from T.
Only the far-west sites at time zero are allowed to change. -/
theorem seed_collar_all_multiples (T P : Nat) :
    ∃ x : Int → Bool,
      (∀ n : Nat, ∀ j : Int, (n:Int)-((T+P:Nat):Int) < j → evol x n j=cell n j) ∧
      (∀ n m : Nat, T≤n → evol x (n+m*P) 0=evol x n 0) := by
  let f (n : Nat) := if n<T then center n else forecast T P (n-T)
  let x := conf (cell 0) f
  have real := realize (cell 0) f
  have first (n : Nat) (hn : n<T+P) : f n=center n := by
    by_cases small : n<T
    · simp [f,small]
    · simp only [f,ite_eq_right small,forecast,Nat.mod_eq_of_lt (show n-T<P by omega),
        show T+(n-T)=n by omega]
  have front : ∀ j : Int, -((T+P:Nat):Int)<j → x j=cell 0 j := by
    apply invert _ _ (fun j hj => real.1 j (by omega)) (T+P)
    intro n hn
    rw [shifted,Nat.zero_add]
    exact (real.2 n).trans (first n hn)
  refine ⟨x,?_,?_⟩
  · intro n j hj
    have v := (ray x (cell 0) (-((T+P:Nat):Int)) front n).1 j (by omega)
    simpa only [shifted,Nat.zero_add] using v
  · intro n m hn
    rw [show evol x (n+m*P) 0=f (n+m*P) from real.2 _,show evol x n 0=f n from real.2 _]
    have hmul : T≤n+m*P := le_trans hn (Nat.le_add_right ..)
    simp only [f,ite_eq_right (Nat.not_lt.mpr hmul),ite_eq_right (Nat.not_lt.mpr hn),forecast,
      show n+m*P-T=(n-T)+m*P by omega,Nat.add_mul_mod_self_right]

private theorem matches_before (T P w : Nat) (hp : 0<P)
    (prior : ∀ t, T≤t → t<w → center (t+P)=center t) :
    ∀ n, T+n < w+P → center (T+n) = forecast T P n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases small : n<P
    · simp [forecast,Nat.mod_eq_of_lt small]
    · have ix : n-P+P=n := by omega
      have st := prior (T+(n-P)) (by omega) (by omega)
      rw [Nat.add_assoc,ix] at st
      have order := ih (n-P) (by omega) (by omega)
      have eq : (n-P)%P=n%P := by
        calc (n-P)%P=((n-P)+P)%P := by simp
             _=n%P := by rw [ix]
      exact st.trans (order.trans (by simp only [forecast,eq]))

/-- If w is the least lag-P disagreement at or after T, its exact western
depth is w+P-T. This includes every intervening phase and arbitrary onsets. -/
theorem exact_depth (T P w : Nat) (hp : 0<P) (hw : T≤w)
    (prior : ∀ t, T≤t → t<w → center (t+P)=center t)
    (hit : center (w+P) ≠ center w) :
    (∀ j : Int, -((w+P-T:Nat):Int)<j → proposed T P j=cell T j) ∧
    proposed T P (-((w+P-T:Nat):Int)) ≠ cell T (-((w+P-T:Nat):Int)) := by
  let d := w+P-T
  have realization := realize (cell T) (forecast T P)
  have front := invert (proposed T P) (cell T) (fun j hj => realization.1 j (by omega)) d
    (fun n hn => by
      rw [shifted]
      exact (realization.2 n).trans (matches_before T P w hp prior n (by dsimp [d] at hn;omega)).symm)
  refine ⟨front,?_⟩
  intro same
  have arrival := (ray _ _ (-(d:Int)) front d).2.mpr same
  rw [neg_add_cancel,show evol (proposed T P) d 0=forecast T P d from realization.2 d,shifted] at arrival
  have eq : forecast T P d = forecast T P (w-T) := by
    rw [show d=(w-T)+P by dsimp [d];omega]; simp [forecast]
  have earlier := matches_before T P w hp prior (w-T) (by omega)
  rw [eq,←earlier] at arrival
  change center (T+(w-T))=center (T+d) at arrival
  rw [show T+(w-T)=w by omega,show T+d=w+P by dsimp [d];omega] at arrival
  exact hit arrival.symm

/-- A bounded center witness entails an actual differing western site. When
P exceeds the launch age, the differing bit is forced black outside the seed row. -/
theorem extract (T P stop : Nat) (hp : 0<P) (detected : Hit T stop P) :
    ∃ w, T≤w ∧ w≤stop ∧ center (w+P)≠center w ∧
      let d := w+P-T
      (∀ j : Int, -(d:Int)<j → proposed T P j=cell T j) ∧
      proposed T P (-(d:Int)) ≠ cell T (-(d:Int)) ∧
      (T<d → proposed T P (-(d:Int))=true) := by
  classical
  let event (t : Nat) := T≤t ∧ t≤stop ∧ center (t+P)≠center t
  have existsEvent : ∃ t,event t := detected
  let w := Nat.find existsEvent
  obtain ⟨lo,hi,diff⟩ := Nat.find_spec existsEvent
  have prior (t : Nat) (ht : T≤t) (hw : t<w) : center (t+P)=center t := by
    by_contra h
    exact (Nat.find_min existsEvent hw) ⟨ht,by dsimp [w] at hw;omega,h⟩
  obtain ⟨near,edge⟩ := exact_depth T P w hp lo prior diff
  refine ⟨w,lo,hi,diff,near,edge,?_⟩
  intro outside
  have z := cell_eq_false_of_lt T (-((w+P-T:Nat):Int)) (by omega)
  rw [z] at edge
  exact Bool.eq_true_of_not_eq_false edge

end Rule30Submission.WesternWitness
