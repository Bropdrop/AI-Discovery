import Barriers
namespace Rule30Submission.Deficit
open Ruliology.CellularAutomata Rule30Diagonals Rule30LeftReset
open Rule30Submission.GlobalRank Rule30Submission.NonlinearParity Rule30Submission.DiagonalRefinement
open Rule30Submission.MaskBarriers

def Dyad {α : Type} (f : ℕ → α) := ∃ e T : ℕ, ∀ t≥T, f (t+2^e)=f t

private theorem extendClock {α : Type} {f : ℕ → α} {e T : ℕ}
    (h : ∀ t≥T, f (t+2^e)=f t) {k : ℕ} (le : e≤k) : ∀ t≥T, f (t+2^k)=f t := by
  obtain ⟨l,hl⟩ := Nat.pow_dvd_pow 2 le
  have rep (n : ℕ) (t : ℕ) (ht : T≤t) : f (t+n*2^e)=f t := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.succ_mul,←Nat.add_assoc,h _ (by omega),ih]
  intro t ht
  rw [hl,Nat.mul_comm]; exact rep _ t ht

private theorem pair {α β : Type} {f : ℕ → α} {g : ℕ → β} (a : Dyad f) (b : Dyad g) :
    Dyad (fun t => (f t,g t)) := by
  obtain ⟨e,T,he⟩ := a; obtain ⟨k,S,hk⟩ := b
  exact ⟨max e k,max T S,fun t ht => Prod.ext (extendClock he (le_max_left ..) _ (by omega))
    (extendClock hk (le_max_right ..) _ (by omega))⟩

def tap (z : ℤ) (t : ℕ) := Rule30Jen.cell t (z-t)

private theorem tap_clock (z : ℤ) (s : ℕ) : Dyad (fun t => tap z (t+s)) := by
  by_cases hz : 0≤z
  · let j := z.toNat
    obtain ⟨B,h⟩ := Rule30LeftAntiPeriod.D_evPer_pow_div_six j
    refine ⟨(j+5)/6,B,fun t ht => ?_⟩
    change tap z (t+2^((j+5)/6)+s)=tap z (t+s)
    rw [show t+2^((j+5)/6)+s=t+s+2^((j+5)/6) by omega]
    change Rule30Jen.cell _ _=Rule30Jen.cell _ _
    rw [show z=(j:ℤ) by dsimp [j]; omega]
    exact h _ (by omega)
  · have white (t : ℕ) : tap z t=false := Rule30Jen.cell_eq_false_of_lt _ _ (by omega)
    exact ⟨0,0,fun _ _ => (white _).trans (white _).symm⟩

/-- Indices 0 and 1 are two white padding coordinates west of the later cone. -/
def west (q u a k t : ℕ) := packetWeight q u a t (2*(q+t)+2-k)

private theorem west_step (q u a j t : ℕ) (late : u+j+2≤t) :
    west q u a (j+2) (t+1) = west q u a j t +
    bit (!tap ((j:ℤ)-2*q) t)*west q u a (j+1) t +
    bit (!tap ((j:ℤ)-1) (t+q))*west q u a (j+2) t := by
  unfold west
  let h := 2*(q+(t+1))+2-(j+2)
  change packetWeight q u a (t+1) h=_
  have h0 : h=2*(q+t)+2-j := by dsimp [h]; omega
  have h1 : h-1=2*(q+t)+2-(j+1) := by omega
  have h2 : h-2=2*(q+t)+2-(j+2) := by omega
  have old : R (h-2) t=tap ((j:ℤ)-2*q) t := by unfold R tap; congr 1; omega
  have new' : R (h-1) (t+q)=tap ((j:ℤ)-1) (t+q) := by unfold R tap; congr 1; omega
  rw [packetWeight,ite_eq_right (by omega : ¬h≤u),old,new',h2,h1,h0]

theorem west_clock (q u a : ℕ) (inside : a≤2*q) (j : ℕ) : Dyad (west q u a j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rcases j with _|j
    · have w (t : ℕ) : west q u a 0 t=0 := outside _ _ _ _ _ (by omega)
      exact ⟨0,0,fun _ _ => (w _).trans (w _).symm⟩
    rcases j with _|j
    · have w (t : ℕ) : west q u a 1 t=0 := outside _ _ _ _ _ (by omega)
      exact ⟨0,0,fun _ _ => (w _).trans (w _).symm⟩
    have clocks := pair (pair (ih j (by omega)) (ih (j+1) (by omega)))
      (pair (tap_clock ((j:ℤ)-2*q) 0) (tap_clock ((j:ℤ)-1) q))
    obtain ⟨e,T,hc⟩ := clocks
    let x := west q u a (j+2)
    let update := fun t (b : Bool) => decide (west q u a j t +
      bit (!tap ((j:ℤ)-2*q) t)*west q u a (j+1) t +
      bit (!tap ((j:ℤ)-1) (t+q))*bit b = 1)
    let B := max T (u+j+2)
    have decode (v : F) : bit (decide (v=1))=v := by fin_cases v <;> rfl
    have step (t : ℕ) (ht : B≤t) : decide (x (t+1)=1)=update t (decide (x t=1)) := by
      dsimp only [update,x]; simp only [decode,west_step q u a j t (by dsimp [B] at ht; omega)]
    have clock (t : ℕ) (ht : B≤t) : update (t+2^e)=update t := by
      have h := hc t (by dsimp [B] at ht; omega)
      simp only [Prod.mk.injEq,Nat.add_zero] at h
      funext b; dsimp [update]; rw [h.1.1,h.1.2,h.2.1,h.2.2]
    have res := transducer_periodic (x:=fun t => decide (x t=1)) step clock
    refine ⟨e+1,B+2^e,fun t ht => ?_⟩
    have h := congrArg bit (res t ht)
    simpa only [decode,Nat.pow_succ',x] using h

theorem distant_coefficient (q u a m C : ℕ) (inside : a≤2*q) :
    ∃ b₀, ∀ b≥b₀, packetWeight q u a (time (C+2^b) m) (rightDepth (C+2^b)) =
      packetWeight q u a (time (C+2^b₀) m) (rightDepth (C+2^b₀)) := by
  let j := 2*q+4*m+4
  obtain ⟨e,T,h⟩ := west_clock q u a inside j
  let B := max e T
  refine ⟨B,fun b hb => ?_⟩
  have idx (p : ℕ) : 2*(q+time p m)+2-j=rightDepth p := by unfold time rightDepth; dsimp [j]; omega
  have phase (k : ℕ) : time (C+2^k) m=(2*C+2+2*m)+2^(k+1) := by unfold time; ring
  have base : T≤time (C+2^B) m := by
    have big : B<2^B := Nat.lt_two_pow_self
    unfold time; dsimp [B] at *; omega
  have div := Nat.dvd_sub (Nat.pow_dvd_pow 2 (show e≤b+1 by dsimp [B] at hb; omega))
    (Nat.pow_dvd_pow 2 (show e≤B+1 by dsimp [B]; omega))
  obtain ⟨l,hl⟩ := div
  have le : 2^(B+1)≤2^(b+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have eq : time (C+2^b) m=time (C+2^B) m+l*2^e := by rw [phase,phase,Nat.mul_comm l]; omega
  have rep (n : ℕ) : west q u a j (time (C+2^B) m+n*2^e)=west q u a j (time (C+2^B) m) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.succ_mul,←Nat.add_assoc,h _ (by omega),ih]
  have key := rep l
  rw [←eq] at key
  simpa only [west,idx] using key
/-- A single threshold works for the entire input packet. -/
theorem stable_mask (q u m C : ℕ) : ∃ B, ∀ b≥B, ∀ c≥B, ∀ a≤2*q,
    packetWeight q u a (time (C+2^b) m) (rightDepth (C+2^b)) =
    packetWeight q u a (time (C+2^c) m) (rightDepth (C+2^c)) := by
  have collect (k : ℕ) (hk : k≤2*q) : ∃ B, ∀ b≥B, ∀ c≥B, ∀ a≤k,
      packetWeight q u a (time (C+2^b) m) (rightDepth (C+2^b)) =
      packetWeight q u a (time (C+2^c) m) (rightDepth (C+2^c)) := by
    induction k with
    | zero =>
      obtain ⟨B,h⟩ := distant_coefficient q u 0 m C hk
      exact ⟨B,fun b hb c hc a ha => (show a=0 by omega) ▸ (h b hb).trans (h c hc).symm⟩
    | succ k ih =>
      obtain ⟨B,h⟩ := ih (by omega)
      obtain ⟨S,g⟩ := distant_coefficient q u (k+1) m C hk
      refine ⟨max B S,fun b hb c hc a ha => ?_⟩
      by_cases earlier : a≤k
      · exact h _ (by omega) _ (by omega) _ earlier
      · exact (show a=k+1 by omega) ▸ (g b (by omega)).trans (g c (by omega)).symm
  exact collect _ le_rfl

/-- Each list element is a full aligned two-tick tile. The endpoints of every
tile are preserved when its two microsteps are exchanged. -/
def exchange {α : Type} (eligible : α → α → Bool) : List (α × α) → List (α × α)
  | [] => []
  | (a,b)::rest => if eligible a b then (b,a)::rest else (a,b)::exchange eligible rest

theorem exchange_twice {α : Type} (e : α → α → Bool) (symm : ∀ a b,e a b=e b a)
    (p : List (α × α)) : exchange e (exchange e p)=p := by
  induction p with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨a,b⟩ := pair
    cases flag : e a b <;> simp [exchange,flag,←symm a b,ih]

/-- The two one-depth paths through a tile differ exactly when the early
blocking bit changes. Rule 30 expresses this as an upstream OR. -/
theorem one_depth_survivor (k t : ℕ) :
    xor (!R (k+2) t) (!R (k+2) (t+1)) = (R (k+1) t || R k t) := by
  rw [R_step]
  cases R (k+2) t <;> cases R (k+1) t <;> cases R k t <;> rfl

/-- A real pair of consecutive early blocking bits forbids the bare swap. -/
theorem unequal_gate_control : (!R 2 0) ≠ (!R 2 1) := by decide +kernel


/-- Enumerate enabled paths, recording the last move at the list head. -/
def paths (q u a : ℕ) : ℕ → ℕ → List (List ℕ)
  | 0,h => if a=h then [[]] else []
  | t+1,h => if h≤u then [] else
      (paths q u a t h).map (0::·) ++
      (if R (h-2) t then [] else (paths q u a t (h-1)).map (1::·)) ++
      (if R (h-1) (t+q) then [] else (paths q u a t (h-2)).map (2::·))

theorem path_parity (q u a t h : ℕ) :
    packetWeight q u a t h=((paths q u a t h).length : F) := by
  induction t generalizing h with
  | zero => by_cases eq : a=h <;> simp [paths,packetWeight,eq]
  | succ t ih =>
    by_cases low : h≤u
    · simp [paths,packetWeight,low]
    · cases b : R (h-2) t <;> cases c : R (h-1) (t+q) <;>
        simp [paths,packetWeight,low,b,c,bit,ih,add_assoc]

/-- Index within the ordered list of enabled micro-paths in one tile. -/
def mate (count i : ℕ) := if i%2=1 then i-1 else if i+1<count then i+1 else i

theorem mate_law {count i : ℕ} (hi : i<count) :
    mate count i<count ∧ mate count (mate count i)=i ∧
    (mate count i=i ↔ i+1=count ∧ count%2=1) := by
  unfold mate
  split_ifs <;> omega

def pairTiles : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (n,i)::xs => if mate n i=i then (n,i)::pairTiles xs else (n,mate n i)::xs

theorem tile_involution (p : List (ℕ × ℕ)) (valid : ∀ x∈p,x.2<x.1) :
    pairTiles (pairTiles p)=p := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨n,i⟩ := x
    have good : i<n := valid (n,i) (by simp)
    by_cases fixed : mate n i=i
    · simp [pairTiles,fixed,ih (fun x hx => valid x (by simp [hx]))]
    · have undo := (mate_law good).2.1
      have moves : i≠mate n i := Ne.symm fixed
      simp [pairTiles,fixed,undo,moves]

theorem two_depth_survivor (x t q : ℕ) :
    xor (xor (!R (x+2) (t+q)) (!R (x+2) (t+q+1)))
      ((!R x t) && (!R (x+1) (t+1))) =
    xor (R (x+1) (t+q) || R x (t+q))
      ((!R x t) && (!R (x+1) (t+1))) := by rw [one_depth_survivor]

/-- Arbitrarily deep singleton diamonds have precisely one enabled ordering
of a stay and a one-depth move. The input depth is 2k+1. -/
theorem frontier_asymmetry (k : ℕ) (pos : 0<k) :
    R (2*k) (k-1)=false ∧ R (2*k) k=true := by
  constructor
  · unfold R; apply Rule30Jen.cell_eq_false_of_lt; omega
  · unfold R
    rw [show (k:ℤ)-(2*k:ℕ)= -(k:ℤ) by omega]
    exact Rule30Jen.cell_left_edge k

/-- Among signatures (offset-eight coefficient, actual parity), isolation
by arbitrary XOR subsets is possible iff a singleton or pair already works. -/
def signature (l : List (Bool × Bool)) : Bool × Bool :=
  l.foldr (fun x s => (xor x.1 s.1,xor x.2 s.2)) (false,false)

theorem short_extraction (l : List (Bool × Bool)) (hit : signature l=(false,true)) :
    (false,true)∈l ∨ ((true,false)∈l ∧ (true,true)∈l) := by
  by_contra! no
  have absent := no.1
  by_cases both : (true,true)∈l
  · have same : ∀ x∈l,x.1=x.2 := by
      rintro ⟨a,b⟩ hx; cases a <;> cases b <;> simp_all
    have eq (p : List (Bool × Bool)) (hp : ∀ x∈p,x.1=x.2) : (signature p).1=(signature p).2 := by
      induction p with
      | nil => rfl
      | cons x xs ih =>
        change xor x.1 (signature xs).1=xor x.2 (signature xs).2
        rw [hp x (by simp),ih (fun y hy => hp y (by simp [hy]))]
    have contra := eq l same; rw [hit] at contra; contradiction
  · have noParity : ∀ x∈l,x.2=false := by
      rintro ⟨a,b⟩ hx; cases a <;> cases b <;> simp_all
    have zero (p : List (Bool × Bool)) (hp : ∀ x∈p,x.2=false) : (signature p).2=false := by
      induction p with
      | nil => rfl
      | cons x xs ih =>
        change xor x.2 (signature xs).2=false
        rw [hp x (by simp),ih (fun y hy => hp y (by simp [hy]))]; rfl
    have contra := zero l noParity; rw [hit] at contra; contradiction
end Rule30Submission.Deficit
