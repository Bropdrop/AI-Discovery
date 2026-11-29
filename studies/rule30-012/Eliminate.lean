import Rule30PrizeKit
import Ruliology.CellularAutomata.Rule30Diagonals
import Ruliology.CellularAutomata.Rule30Window

namespace Rule30Submission.Eliminate
open Ruliology.CellularAutomata Rule30Jen

abbrev Field := Int → Bool
abbrev Gate := Nat → Int → Bool
def mix (c r l x y : Bool) := xor l (xor (c && x) (r && y))

def run (c r : Gate) (z : Field) : Nat → Field
  | 0 => z
  | t+1 => fun p => mix (c t p) (r t p) (run c r z t (p-1))
      (run c r z t p) (run c r z t (p+1))

def mid (B : Nat) : Gate := fun t p => !(cell (B+t) (p+1))
def right (A : Nat) : Gate := fun t p => !(cell (A+t) p)
-- Select the other division of the quadratic term: the RIGHT coefficient
-- is gated by the OLDER center. Thus mid uses the YOUNGER right input.
def packet (A B : Nat) : Field := fun p => xor (cell A p) (cell B p)

theorem actual (A B t : Nat) (p : Int) :
    run (mid A) (right B) (packet A B) t p = packet (A+t) (B+t) p := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    simp only [run,ih,packet,cell,mid,right,mix,rule]
    generalize cell (A+t) (p-1)=a; generalize cell (A+t) p=b
    generalize cell (A+t) (p+1)=c; generalize cell (B+t) (p-1)=d
    generalize cell (B+t) p=e; generalize cell (B+t) (p+1)=f
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

def pulse (x : Int) : Field := fun p => decide (p=x)
theorem cone (c r : Gate) (x : Int) (t : Nat) (p : Int)
    (h : x < p-t ∨ p+t < x) : run c r (pulse x) t p=false := by
  induction t generalizing p with
  | zero => simp only [run,pulse,decide_eq_false_iff_not]; omega
  | succ t ih =>
    simp only [run,ih (p-1) (by rcases h with h|h <;> omega),
      ih p (by rcases h with h|h <;> omega),ih (p+1) (by rcases h with h|h <;> omega)]
    simp [mix]

theorem west (c r : Gate) (t : Nat) (p : Int) :
    run c r (pulse (p-t)) t p=true := by
  induction t generalizing p with
  | zero => simp [run,pulse]
  | succ t ih =>
    simp only [run,cone c r (p-((t+1:Nat):Int)) t p (Or.inl (by omega)),
      cone c r (p-((t+1:Nat):Int)) t (p+1) (Or.inl (by omega))]
    rw [show p-((t+1:Nat):Int)=p-1-t by omega,ih]
    simp [mix]

-- If the first inward edge is closed, no fastest east pulse reaches the observer.
theorem east_block (c r : Gate) (x : Int) (h : r 0 (x-1)=false) (k : Nat) :
    run c r (pulse x) (k+1) (x-(k+1:Nat))=false := by
  induction k with
  | zero =>
    simp [run,pulse,mix,h,show x-1-1≠x by omega,show x-1≠x by omega]
  | succ k ih =>
    let p : Int := x-((k+1+1:Nat):Int)
    change mix (c (k+1) p) (r (k+1) p) _ _ _ = false
    have e : p+1=x-((k+1:Nat):Int) := by dsimp [p]; omega
    rw [cone c r x (k+1) (p-1) (Or.inr (by dsimp [p]; omega)),
      cone c r x (k+1) p (Or.inr (by dsimp [p]; omega)),e,ih]
    simp [mix]

abbrev Aug := Option Int → Bool
def obs (c r : Gate) (z : Field) (n : Nat) : Aug
  | none => run c r z n 0
  | some x => run c r (pulse x) n 0

-- Remove west columns in descending order of distance, using older observations.
def clear (O : Nat → Aug) : Nat → Aug → Aug
  | 0,v => v
  | k+1,v => clear O k (fun x => xor (v x) (v (some (-(k:Int))) && O k x))

theorem clear_fixed (O : Nat → Aug) (k : Nat) (v : Aug) (x : Option Int)
    (hz : ∀ s<k, O s x=false) : clear O k v x=v x := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [clear,ih _ (fun s hs => hz s (by omega)),hz k (by omega)]
    simp

theorem clear_zero (O : Nat → Aug)
    (diag : ∀ n : Nat, O n (some (-(n:Int)))=true)
    (outside : ∀ n j : Nat, n<j → O n (some (-(j:Int)))=false)
    (k : Nat) (v : Aug) (j : Nat) (hj : j<k) :
    clear O k v (some (-(j:Int)))=false := by
  induction k generalizing v with
  | zero => omega
  | succ k ih =>
    rw [clear]
    by_cases e : j=k
    · subst j
      rw [clear_fixed _ _ _ _ (fun s hs => outside s k hs),diag]
      simp
    · exact ih _ (by omega)

def reduced (c r : Gate) (z : Field) (n : Nat) := clear (obs c r z) n (obs c r z n)

theorem eliminated (c r : Gate) (z : Field) (n : Nat) :
    (reduced c r z n (some (-(n:Int)))=true) ∧
    (∀ j : Nat, j<n → reduced c r z n (some (-(j:Int)))=false) := by
  have hd : ∀ k : Nat, obs c r z k (some (-(k:Int)))=true := fun k => by
    simpa [obs] using west c r k 0
  have ho : ∀ k j : Nat, k<j → obs c r z k (some (-(j:Int)))=false := fun k j h => by
    apply cone; left; omega
  exact ⟨(clear_fixed _ _ _ _ (fun s hs => ho s n hs)).trans (hd n),
    fun j hj => clear_zero _ hd ho n _ j hj⟩

theorem silent (c r : Gate) (z : Field) (n : Nat)
    (h : ∀ k≤n, run c r z k 0=false) : reduced c r z n none=false :=
  (clear_fixed _ _ _ _ (fun k hk => h k (by omega))).trans (h n le_rfl)

theorem even_one (m : Nat) : Rule30Diagonals.R 1 (2*m+1)=true := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [show 2*(m+1)+1=2*m+1+2^1 by omega,Rule30Diagonals.R_periodic,ih]

theorem east_eliminated (A m : Nat) (z : Field) :
    reduced (mid A) (right (2*m+1)) z (2*m+1) (some ((2*m+1:Nat):Int))=false := by
  let N := 2*m+1
  have gate : right N 0 ((N:Int)-1)=false := by
    have h := even_one m
    simpa [right,Rule30Diagonals.R,N] using congrArg Bool.not h
  rw [reduced,clear_fixed]
  · simpa [obs,N] using east_block (mid A) (right N) (N:Int) gate (2*m)
  · intro k hk
    apply cone; right; omega

-- A closed vertical right-input gate erases a whole eastern strip at once.
theorem shutter (c r : Gate) (h x : Int) (w : Nat) (hx : h<x)
    (closed : ∀ s<w, r s h=false) (t : Nat) (p : Int) (hp : p≤h)
    (ht : (t:Int)≤w+h-p) : run c r (pulse x) t p=false := by
  induction t generalizing p with
  | zero => simp only [run,pulse,decide_eq_false_iff_not]; omega
  | succ t ih =>
    simp only [run]
    rw [ih (p-1) (by omega) (by omega),ih p hp (by omega)]
    by_cases e : p=h
    · subst p
      rw [closed t (by omega)]
      simp [mix]
    · rw [ih (p+1) (by omega) (by omega)]
      simp [mix]

private theorem reset (k t v : Nat) :
    Rule30Diagonals.R k (t+v*2^k)=Rule30Diagonals.R k t := by
  induction v with
  | zero => simp
  | succ v ih => rw [Nat.succ_mul,←Nat.add_assoc,Rule30Diagonals.R_periodic,ih]

private theorem dyad_reset (k t j : Nat) (hk : k≤j) :
    Rule30Diagonals.R k (2^j+t)=Rule30Diagonals.R k t := by
  rw [show j=k+(j-k) by omega, Nat.pow_add]
  rw [Nat.add_comm, Nat.mul_comm]
  exact reset _ _ _

theorem two_tick_shutter (j : Nat) (hj : 3≤j) :
    ∀ s<2, right (2^j+1) s (((2^j+1:Nat):Int)-2)=false := by
  intro s hs
  have e : s=0 ∨ s=1 := by omega
  rcases e with rfl|rfl
  · have bit := dyad_reset 2 1 j (by omega)
    have one : Rule30Diagonals.R 2 1=true := by decide
    simpa [right,Rule30Diagonals.R] using congrArg Bool.not (bit.trans one)
  · have bit := dyad_reset 3 2 j hj
    have one : Rule30Diagonals.R 3 2=true := by decide
    have eq : (((2^j+2:Nat):Int)-3)=((2^j+1:Nat):Int)-2 := by omega
    unfold right; rw [show 2^j+1+1=2^j+2 by omega]
    change cell (2^j+2) (((2^j+2:Nat):Int)-3)=_ at bit
    rw [eq] at bit
    rw [bit,one]; rfl

theorem east_strip (A j : Nat) (hj : 3≤j) (z : Field) (x : Int)
    (hx : ((2^j+1:Nat):Int)-2<x) :
    reduced (mid A) (right (2^j+1)) z (2^j+1) (some x)=false := by
  have r0 : 8≤2^j := by exact Nat.pow_le_pow_right (show 0 < 2 by decide) hj
  have h (k : Nat) (hk : k≤2^j+1) :
      obs (mid A) (right (2^j+1)) z k (some x)=false :=
    shutter _ _ _ _ 2 hx (two_tick_shutter j hj) k 0 (by omega) (by omega)
  exact (clear_fixed _ _ _ _ (fun k hk => h k (by omega))).trans (h _ le_rfl)

def parity {α : Type} (f : α → Bool) : List α → Bool
  | [] => false
  | x::xs => xor (f x) (parity f xs)

private theorem addmix (c r l m n L M N : Bool) :
    mix c r (xor l L) (xor m M) (xor n N)=xor (mix c r l m n) (mix c r L M N) := by
  revert c r l m n L M N; decide +kernel

private theorem mix_parity (c r : Bool) (l m n : Field) (xs : List Int) :
    mix c r (parity l xs) (parity m xs) (parity n xs)=
    parity (fun x => mix c r (l x) (m x) (n x)) xs := by
  induction xs with
  | nil => simp [parity,mix]
  | cons x xs ih => simp only [parity,addmix,ih]

theorem superpose (c r : Gate) (xs : List Int) (n : Nat) (p : Int) :
    run c r (fun q => parity (fun x => pulse x q) xs) n p =
      parity (fun x => run c r (pulse x) n p) xs := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simpa only [run,ih] using
      (mix_parity (c n p) (r n p) (fun x => run c r (pulse x) n (p-1))
        (fun x => run c r (pulse x) n p) (fun x => run c r (pulse x) n (p+1)) xs)

private theorem addrow (b v w V W : Bool) :
    xor (xor v V) (b && xor w W)=xor (xor v (b && w)) (xor V (b && W)) := by
  revert b v w V W; decide +kernel

private theorem parity_row (v w : Field) (b : Bool) (xs : List Int) :
    xor (parity v xs) (b && parity w xs)=parity (fun x => xor (v x) (b && w x)) xs := by
  induction xs with
  | nil => simp [parity]
  | cons x xs ih => simp only [parity,addrow,ih]

def Sound (xs : List Int) (v : Aug) := v none=parity (fun x => v (some x)) xs

theorem clear_sound (xs : List Int) (O : Nat → Aug) (ho : ∀ k, Sound xs (O k))
    (n : Nat) (v : Aug) (hv : Sound xs v) : Sound xs (clear O n v) := by
  induction n generalizing v with
  | zero => exact hv
  | succ n ih =>
    apply ih
    unfold Sound at *
    dsimp only
    rw [hv,ho n]
    exact parity_row _ _ _ _

theorem reduced_sound (c r : Gate) (xs : List Int) (z : Field)
    (hz : z=fun q => parity (fun x => pulse x q) xs) (n : Nat) :
    Sound xs (reduced c r z n) := by
  subst z
  have h (k : Nat) : Sound xs (obs c r (fun q => parity (fun x => pulse x q) xs) k) :=
    superpose c r xs k 0
  exact clear_sound _ _ h _ _ (h n)

theorem collar (A j h : Nat) (hh : 3≤h) (hj : h≤j)
    (hy : (A:Int)<((2^j+1:Nat):Int)-h) :
    packet A (2^j+1) (((2^j+1:Nat):Int)-h)=false := by
  have e := dyad_reset h 1 j hj
  have w : Rule30Diagonals.R h 1=false := cell_eq_false_of_lt 1 _ (by omega)
  unfold packet
  rw [Rule30Diagonals.cell_eq_false_of_gt _ _ hy]
  simpa only [Bool.false_xor,Rule30Diagonals.R] using (e.trans w)


private theorem pulse_list (xs : List Int) (hd : xs.Nodup) (q : Int) :
    parity (fun x => pulse x q) xs = decide (q∈xs) := by
  induction xs with
  | nil => simp [parity]
  | cons y ys ih =>
    obtain ⟨hy,ht⟩ := List.nodup_cons.mp hd
    simp only [parity,ih ht]
    by_cases e : q=y
    · subst q; simp [pulse,hy]
    · simp [pulse,e]

noncomputable def others (A B : Nat) := ((Finset.Icc (-(B:Int)+1) (B:Int)).filter
  (fun x => packet A B x=true)).toList

private theorem support (A B : Nat) (ab : A<B) :
    packet A B=fun q => parity (fun x => pulse x q) ((-(B:Int))::others A B) := by
  have hd : ((-(B:Int))::others A B).Nodup := by
    apply List.nodup_cons.mpr
    exact ⟨by simp [others],Finset.nodup_toList _⟩
  funext q
  rw [pulse_list _ hd]
  by_cases e : q= -(B:Int)
  · subst q; simp [packet,cell_left_edge,cell_eq_false_of_lt A (-(B:Int)) (by omega)]
  · by_cases h : -(B:Int)+1≤q ∧ q≤B
    · simp [others,e,h.1,h.2]
    · have z : packet A B q=false := by
        unfold packet
        rcases lt_or_ge q (-(B:Int)+1) with u|u
        · rw [cell_eq_false_of_lt A _ (by omega),cell_eq_false_of_lt B _ (by omega)]; rfl
        · rw [Rule30Diagonals.cell_eq_false_of_gt A _ (by omega),
            Rule30Diagonals.cell_eq_false_of_gt B _ (by omega)]; rfl
      simp [others,z,e]

private theorem parity_trim (f : Field) (keep : Int → Bool) (xs : List Int)
    (h : ∀ x∈xs, keep x=false → f x=false) :
    parity f xs=parity f (xs.filter keep) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have tail := ih (fun y hy => h y (by simp [hy]))
    cases e : keep x
    · simp [e,parity,h x (by simp) e,tail]
    · simp [e,parity,tail]

-- Exact remaining eastern parity for every older dyadic exponent, with a free
-- younger age. The east collar deeper than two can also be read using 'collar'.
theorem residual (A j : Nat) (hj : 3≤j) (hA : A<2^j+1) :
    let B := 2^j+1
    let V := reduced (mid A) (right B) (packet A B) B
    V none = xor true (parity (fun x => V (some x))
      ((others A B).filter (fun x => decide (0<x ∧ x≤(B:Int)-2)))) := by
  let B := 2^j+1
  let V := reduced (mid A) (right B) (packet A B) B
  change V none=_
  have sound := reduced_sound (mid A) (right B) _ _ (support A B hA) B
  have westSide := eliminated (mid A) (right B) (packet A B) B
  change V none=xor (V (some (-(B:Int)))) _ at sound
  have ww : V (some (-(B:Int)))=true := westSide.1
  rw [ww] at sound
  rw [sound]
  congr 1
  apply parity_trim
  intro x hx hk
  have inside : -(B:Int)+1≤x ∧ x≤B := by
    simp only [others,Finset.mem_toList,Finset.mem_filter,Finset.mem_Icc] at hx
    exact hx.1
  simp only [decide_eq_false_iff_not] at hk
  by_cases pos : 0<x
  · exact east_strip A j hj _ x (by omega)
  · let k := (-x).toNat
    have eq : x= -(k:Int) := by dsimp [k]; omega
    exact eq ▸ westSide.2 k (by dsimp [k]; omega)

private theorem gap (n : Nat) : n+3 < 2^(n+2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n+1+2=(n+2)+1 by omega,Nat.pow_succ]
    omega

theorem dyadic_collar (i j h : Nat) (hij : i<j) (hj : 3≤j) (lo : 3≤h) (hi : h≤j) :
    packet (2^i+1) (2^j+1) (((2^j+1:Nat):Int)-h)=false := by
  apply collar _ _ _ lo hi
  let n := j-3
  have e : j=n+3 := by dsimp [n]; omega
  have g := gap n
  have small : 2^i≤2^(n+2) := Nat.pow_le_pow_right (by decide : 0<2) (by omega)
  have big : 2^j=2^(n+2)*2 := by rw [e,Nat.pow_succ]
  omega

noncomputable def easternParity (A B : Nat) :=
  parity (fun x => reduced (mid A) (right B) (packet A B) B (some x))
    ((others A B).filter (fun x => decide (0<x ∧ x≤(B:Int)-2)))

theorem witness_of_even (i j : Nat) (hij : i<j) (hj : 3≤j)
    (even : easternParity (2^i+1) (2^j+1)=false) :
    ∃ t : Nat, 1≤t ∧ t≤2^j+2 ∧ cell (t+2^i) 0≠cell (t+2^j) 0 := by
  let A := 2^i+1
  let B := 2^j+1
  have ab : A<B := by
    dsimp [A,B]; exact Nat.succ_lt_succ (Nat.pow_lt_pow_right (by decide : 1<2) hij)
  have eq := residual A j hj ab
  change reduced (mid A) (right B) (packet A B) B none=xor true (easternParity A B) at eq
  rw [even] at eq
  by_contra! allSame
  have h (k : Nat) (hk : k≤B) : run (mid A) (right B) (packet A B) k 0=false := by
    have same := allSame (1+k) (by omega) (by dsimp [B] at hk; omega)
    rw [actual,packet]
    dsimp [A,B]
    rw [show 2^i+1+k=1+k+2^i by omega,show 2^j+1+k=1+k+2^j by omega,same]
    simp
  rw [silent _ _ _ _ h] at eq
  contradiction


private theorem center_read (a : Nat) : cell a 0=(Rule30Window.row a a).testBit a := by
  simpa using (Rule30Window.row_testBit a a le_rfl a).symm

def selected (a b : Nat) (ages : List Nat) :=
  parity (fun k => xor (cell (a+k) 0) (cell (b+k) 0)) ages

theorem controls :
    selected 3 9 [0,2,3,8,9]=true ∧ selected 5 17 [1,2,3,7,8,10,15,16,17]=false := by
  simp only [selected,center_read]
  decide +kernel

end Rule30Submission.Eliminate
