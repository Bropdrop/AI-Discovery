import WesternParity
import Ruliology.CellularAutomata.Rule30Prize

namespace Rule30Submission.FixedOnset
open Ruliology.CellularAutomata Rule30Jen CorrelatedWindows

private theorem tail {f : Nat → Bool} (a : Nat) (h : ¬ EventuallyPeriodic f) :
    ¬ EventuallyPeriodic (fun k => f (a+k)) := by
  rintro ⟨T,p,hp,fix_⟩
  apply h
  refine ⟨a+T,p,hp,?_⟩
  intro t ht
  have eq := fix_ (t-a) (by omega)
  simpa only [←Nat.add_assoc,show a+(t-a)=t by omega] using eq

private abbrev z (t : Nat) := cell t (-1)

private theorem edge (t : Nat) :
    z t = xor (cell (t+1) 0) (cell t 0 || cell t 1) := cell_left t 0

/-- Along one refined clock phase the western neighbor is constant, while its
one-tick successor is a nonperiodic sequence. The starting age and refinement
are chosen once, independently of every future comparison length. -/
theorem anchor (T P : Nat) (hp : 0 < P)
    (clock : ∀ t, T ≤ t → cell (t+P) 0 = cell t 0) :
    ∃ B q : Nat, T ≤ B ∧ 0 < q ∧
      (∀ k, z (B+k*(q*P)) = z B) ∧
      ¬ EventuallyPeriodic (fun k => z (B+k*(q*P)+1)) := by
  classical
  obtain ⟨a,ha,black⟩ : ∃ a, T ≤ a ∧ cell a 0 = true := by
    by_contra! h
    exact Rule30Prize.no_column_eventually_constant 0 ⟨T,false,fun t ht => by simpa using h t ht⟩
  let g := fun r k : Nat => z (a+r+k*P)
  have cconst (s k : Nat) : cell (a+s+k*P) 0 = cell (a+s) 0 :=
    periodic_mul (f:=fun t => cell t 0) (P:=P) (T:=T) clock k (a+s) (by omega)
  have trivial : EventuallyPeriodic (g 0) := by
    have fixed (k : Nat) : g 0 k = z a := by
      change z (a+0+k*P) = z a
      rw [edge,edge,show a+0+k*P+1=a+1+k*P by omega,cconst 1,cconst 0,Nat.add_zero,black]
      simp [black]
    exact ⟨0,1,by decide,fun k _ => (fixed _).trans (fixed k).symm⟩
  have bad : ¬ EventuallyPeriodic z := fun h => jen (-1) 0 (by decide) ⟨h,T,P,hp,clock⟩
  obtain ⟨j,bad_j⟩ := WesternParity.phase _ P hp (tail a bad)
  have ex : ∃ j, ¬ EventuallyPeriodic (g j) := by
    refine ⟨j.val,?_⟩
    simpa only [g,Nat.add_assoc] using bad_j
  let i := Nat.find ex
  have post := Nat.find_spec ex
  change ¬ EventuallyPeriodic (g i) at post
  have hi : 0 < i := by
    by_contra! h
    exact post (by simpa only [show i=0 by omega] using trivial)
  let l := i-1
  have li : l+1=i := by dsimp [l]; omega
  have pre : EventuallyPeriodic (g l) := by
    by_contra h
    have le := Nat.find_min' ex h
    change i ≤ l at le
    omega
  obtain ⟨S,q,hq,fix_⟩ := pre
  obtain ⟨r,active⟩ := WesternParity.phase _ q hq (tail S post)
  let B := a+l+(S+r.val)*P
  refine ⟨B,q,by dsimp [B]; omega,hq,?_,?_⟩
  · intro k
    have same := periodic_mul (f:=g l) fix_ k (S+r.val) (by omega)
    change z (a+l+(S+r.val+k*q)*P) = z B at same
    simpa only [B,Nat.add_mul,Nat.mul_assoc,Nat.add_assoc] using same
  · have eq : (fun k => z (B+k*(q*P)+1)) =
        (fun k => g i (S+(r.val+k*q))) := by
      funext k
      dsimp [g,B]
      congr 1
      rw [←li]
      ring
    rwa [eq]

private theorem slide_change {f : Nat → Bool} (Q a n : Nat) (h : f a ≠ f (a+n*Q)) :
    block f Q a n ≠ block f Q (a+Q) n := by
  intro same
  have eq := slide f Q a n
  rw [same] at eq
  exact h ((by decide : ∀ v x y : Bool, xor v v=xor x y → x=y) _ _ _ eq)

/-- One fixed white successor phase, after one period refinement, supplies
simultaneous western and eastern changes for every positive block length. -/
theorem synchronized (T P : Nat) (hp : 0 < P)
    (clock : ∀ t, T ≤ t → cell (t+P) 0 = cell t 0) :
    ∃ B q : Nat, T ≤ B ∧ 0 < q ∧
      (∀ k, cell (B+k*(q*P)) (-1)=cell B (-1) ∧ cell (B+k*(q*P)+1) 0=false) ∧
      ∀ n, 0 < n → ∀ K, ∃ k, K ≤ k ∧
        let Q := q*P
        let a := B+k*Q
        block (fun t => cell t (-2)) Q a n ≠ block (fun t => cell t (-2)) Q (a+Q) n ∧
        block (fun t => cell (t+1) 1) Q a n ≠ block (fun t => cell (t+1) 1) Q (a+Q) n ∧
        block emptyPair Q a n ≠ block emptyPair Q (a+Q) n := by
  classical
  obtain ⟨B,q,late,hq,pre,post⟩ := anchor T P hp clock
  let Q := q*P
  let A := fun k : Nat => B+k*Q
  have c (k s : Nat) : cell (A k+s) 0=cell (B+s) 0 := by
    rw [show A k+s=B+s+(k*q)*P by dsimp [A,Q]; ring]
    exact periodic_mul (f:=fun t => cell t 0) (P:=P) (T:=T) clock (k*q) (B+s) (by omega)
  have white : cell (B+1) 0=false := by
    by_contra wrong
    have black : cell (B+1) 0 = true := by cases hx : cell (B+1) 0 <;> simp_all
    apply post
    have same (k : Nat) : z (A k+1)=z (B+1) := by
      rw [edge,edge,show A k+1+1=A k+2 by omega,c k 2,c k 1,black]
      rfl
    exact ⟨0,1,by decide,fun k _ => (same _).trans (same k).symm⟩
  refine ⟨B,q,late,hq,fun k => ⟨pre k,(c k 1).trans white⟩,?_⟩
  intro n hn K
  obtain ⟨k,hk,split_⟩ : ∃ k, K ≤ k ∧ z (A k+1) ≠ z (A (k+n)+1) := by
    by_contra! same
    exact post ⟨K,n,hn,fun k hk => (same k hk).symm⟩
  have ewhite (j : Nat) : cell (A j+1) 0=false := (c j 1).trans white
  have c0 (j : Nat) : cell (A j) 0=cell B 0 := by simpa using c j 0
  have west (j : Nat) : z (A j+1)=xor (cell (A j) (-2)) (z B || cell B 0) := by
    change rule (cell (A j) (-2)) (z (A j)) (cell (A j) 0)=_
    rw [rule,pre j,c0 j]
  have east (j : Nat) : z (A j+1)=xor (cell (B+2) 0) (cell (A j+1) 1) := by
    rw [edge,show A j+1+1=A j+2 by omega,c j 2,ewhite j]
    rfl
  have xsplit : cell (A k+1) 1 ≠ cell (A (k+n)+1) 1 := by
    intro he; exact split_ (by rw [east k,east (k+n),he])
  have source (j : Nat) : cell (A j+1) 1=xor (cell B 0) (!(emptyPair (A j))) := by
    change xor (cell (A j) 0) (cell (A j) 1 || cell (A j) 2) = _
    rw [c0 j]; simp [emptyPair]
  have ae : A (k+n)=A k+n*Q := by dsimp [A]; rw [Nat.add_mul]; omega
  refine ⟨k,hk,?_⟩
  dsimp only
  refine ⟨slide_change Q (A k) n ?_,slide_change Q (A k) n ?_,slide_change Q (A k) n ?_⟩
  · rw [←ae]
    intro he
    exact split_ (by rw [west k,west (k+n),he])
  · simpa only [←ae] using xsplit
  · rw [←ae]
    intro he
    exact xsplit (by rw [source k,source (k+n),he])

end Rule30Submission.FixedOnset
