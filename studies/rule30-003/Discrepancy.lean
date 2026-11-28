import Rule30Submission
import Ruliology.CellularAutomata.Rule30MaskedJen
import Ruliology.CellularAutomata.Rule30EtherWallWitness
import Ruliology.CellularAutomata.Rule30GateTrap
import Ruliology.CellularAutomata.Rule30FiniteMaskedJen

namespace Rule30Submission.Sync

open Ruliology.CellularAutomata Rule30Jen Rule30Prize

def delta (P t : Nat) (i : Int) := xor (cell t i) (cell (t+P) i)
def escape (P t : Nat) (i : Int) :=
  xor (delta P t (i-1)) ((!cell t i) && delta P t (i+1))
def gate (P t : Nat) (i : Int) := !cell (t+P) (i+1)

private theorem xor0 (a b : Bool) : xor a b = false ↔ a=b := by cases a <;> cases b <;> decide
private theorem xor1 (a b : Bool) : xor a b = true ↔ a≠b := by cases a <;> cases b <;> decide

private theorem two_rules (l c r L C R : Bool) :
    xor (rule l c r) (rule L C R) =
    xor (xor (xor l L) ((!c) && xor r R)) ((!R) && xor c C) := by
  cases l <;> cases c <;> cases r <;> cases L <;> cases C <;> cases R <;> rfl

/-- Exact factored finite difference, including at an already mismatched site. -/
theorem discrepancy_step (P t : Nat) (i : Int) :
    delta P (t+1) i = xor (escape P t i) (gate P t i && delta P t i) := by
  unfold delta escape gate
  rw [show t+1+P=t+P+1 by omega]
  exact two_rules _ _ _ _ _ _

/-- Expansion about the earlier row exposes the quadratic mixed difference. -/
theorem nonlinear_recurrence (P t : Nat) (i : Int) :
    delta P (t+1) i = xor (delta P t (i-1))
      (xor ((!cell t (i+1)) && delta P t i)
        (xor ((!cell t i) && delta P t (i+1)) (delta P t i && delta P t (i+1)))) := by
  rw [discrepancy_step]
  unfold escape gate
  generalize delta P t (i-1) = a
  generalize delta P t i = b
  unfold delta
  cases a <;> cases b <;> cases cell t i <;> cases cell t (i+1) <;> cases cell (t+P) (i+1) <;> rfl

theorem event_iff (P t : Nat) (i : Int) : escape P t i = true ↔
    (cell t i = false ∧ delta P t (i-1) ≠ delta P t (i+1)) ∨
    (cell t i = true ∧ delta P t (i-1) = true) := by
  unfold escape
  cases cell t i <;> cases delta P t (i-1) <;> cases delta P t (i+1) <;> decide

/-- Weights are products of gates strictly after an impulse. -/
def pass (P : Nat) (i : Int) (a : Nat) : Nat → Bool
  | 0 => true
  | n+1 => pass P i a n && gate P (a+n) i

def impulses (P : Nat) (i : Int) (a : Nat) (n : Nat) : Bool :=
  (List.range n).foldl (fun v j => xor v
    (escape P (a+j) i && pass P i (a+j+1) (n-1-j))) false

private def response (P : Nat) (i : Int) (a : Nat) : Nat → Bool
  | 0 => false
  | n+1 => xor (escape P (a+n) i) (gate P (a+n) i && response P i a n)

private theorem propagate_fold (l : List Nat) (f : Nat → Bool) (v g : Bool) :
    l.foldl (fun s j => xor s (f j && g)) (v && g) =
      (l.foldl (fun s j => xor s (f j)) v && g) := by
  induction l generalizing v with
  | nil => rfl
  | cons j l ih =>
    simp only [List.foldl_cons]
    have eq : xor (v && g) (f j && g) = (xor v (f j) && g) := by
      cases v <;> cases g <;> cases f j <;> rfl
    rw [eq,ih]

private theorem fold_same (l : List Nat) (f g : Bool → Nat → Bool) (v : Bool)
    (h : ∀ j ∈ l, ∀ a, f a j = g a j) : l.foldl f v = l.foldl g v := by
  induction l generalizing v with
  | nil => rfl
  | cons j l ih =>
    simp only [List.foldl_cons]
    rw [h j (by simp) v]
    exact ih _ (fun n hn => h n (by simp [hn]))

private theorem response_eq (P : Nat) (i : Int) (a n : Nat) :
    response P i a n = impulses P i a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [response,ih]
    unfold impulses
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, Nat.add_sub_cancel, Nat.sub_self, pass, Bool.and_true]
    have eq : (List.range n).foldl (fun s j => xor s
        (escape P (a+j) i && pass P i (a+j+1) (n-j))) false =
      (List.range n).foldl (fun s j => xor s
        ((escape P (a+j) i && pass P i (a+j+1) (n-1-j)) && gate P (a+n) i)) false := by
      apply fold_same
      intro j hj v
      have hj' := List.mem_range.mp hj
      rw [show n-j=(n-1-j)+1 by omega, pass, show a+j+1+(n-1-j)=a+n by omega, Bool.and_assoc]
    rw [eq, ← Bool.false_and (gate P (a+n) i), propagate_fold]
    simp [Bool.xor_comm, Bool.and_comm]

/-- Weighted balance on any time block, including an entire proposed period. -/
theorem block_balance (P : Nat) (i : Int) (a n : Nat) :
    delta P (a+n) i = xor (delta P a i && pass P i a n) (impulses P i a n) := by
  rw [← response_eq]
  induction n with
  | zero => simp [pass,response]
  | succ n ih =>
    rw [Nat.add_succ, discrepancy_step, ih, pass, response]
    cases delta P a i <;> cases pass P i a n <;> cases response P i a n <;>
      cases gate P (a+n) i <;> cases escape P (a+n) i <;> rfl

/-- Silence of the two-color event eventually gives agreement at the SAME lag,
even if the two initial readings differ. A black later right cell clears memory. -/
theorem quiet_iff_lag_agreement (P : Nat) (i : Int) :
    (∃ T, ∀ t ≥ T, escape P t i = false) ↔
    ∃ T, ∀ t ≥ T, cell (t+P) i = cell t i := by
  constructor
  · rintro ⟨T,h⟩
    have reset : ∃ s ≥ T+P, cell s (i+1) = true := by
      by_contra! hnone
      apply no_column_eventually_constant (i+1) ⟨T+P,false,?_⟩
      intro t ht
      simpa using hnone t ht
    obtain ⟨s,hs,black⟩ := reset
    let b := s-P
    have hb : T ≤ b := by dsimp [b]; omega
    have hg : gate P b i = false := by
      unfold gate
      rw [show b+P=s by dsimp [b]; omega,black]; rfl
    have start : delta P (b+1) i = false := by rw [discrepancy_step,h b hb,hg]; rfl
    refine ⟨b+1,fun t ht => ?_⟩
    have allzero : ∀ k, delta P (b+1+k) i = false := by
      intro k
      induction k with
      | zero => exact start
      | succ k ih => rw [Nat.add_succ,discrepancy_step,h _ (by omega),ih]; simp
    have z : delta P t i = false := by simpa [Nat.add_sub_of_le ht] using allzero (t-(b+1))
    exact ((xor0 _ _).mp z).symm
  · rintro ⟨T,h⟩
    refine ⟨T,fun t ht => ?_⟩
    have z (n : Nat) (hn : T ≤ n) : delta P n i = false := (xor0 _ _).mpr (h n hn).symm
    have e := discrepancy_step P t i
    simpa [z t ht,z (t+1) (by omega)] using e.symm

/-- The user's two events, without an initial-difference alternative. -/
theorem problem1_iff_cofinal_events : Problem1 ↔
    ∀ P, 0 < P → ∀ T, ∃ t ≥ T,
    (center t = false ∧ delta P t (-1) ≠ delta P t 1) ∨
    (center t = true ∧ delta P t (-1) = true) := by
  constructor
  · intro goal P hp T
    by_contra! h
    have quiet : ∀ t ≥ T, escape P t 0 = false := by
      intro t ht
      cases e : escape P t 0 with
      | false => rfl
      | true =>
        rcases (event_iff P t 0).mp e with ha | ha
        · exact False.elim (ha.2 ((h t ht).1 ha.1))
        · exact False.elim ((h t ht).2 ha.1 ha.2)
    obtain ⟨B,per⟩ := (quiet_iff_lag_agreement P 0).mp ⟨T,quiet⟩
    exact goal ⟨B,P,hp,per⟩
  · intro h ⟨T,P,hp,per⟩
    obtain ⟨B,quiet⟩ := (quiet_iff_lag_agreement P 0).mpr ⟨T,per⟩
    obtain ⟨t,ht,e⟩ := h P hp B
    have yes := (event_iff P t 0).mpr e
    rw [quiet t ht] at yes
    contradiction

/-- Equal full strip, white outer receiver, and different incoming bits. -/
def Fork (W x y : Nat) : Prop :=
  (∀ j : Nat, j ≤ W → cell x j = cell y j) ∧
    cell x W = false ∧ cell x ((W:Int)+1) ≠ cell y ((W:Int)+1)

private theorem strip_step {W x y : Nat}
    (eq : ∀ j : Nat, j ≤ W → cell x j = cell y j)
    (edge : cell x W = false → cell x ((W:Int)+1) = cell y ((W:Int)+1))
    (c : center (x+1) = center (y+1)) :
    ∀ j : Nat, j ≤ W → cell (x+1) j = cell (y+1) j := by
  intro j hj
  cases j with
  | zero => exact c
  | succ j =>
    change rule (cell x _) (cell x _) (cell x _) = rule (cell y _) (cell y _) (cell y _)
    rw [show ((j+1:Nat):Int)-1=(j:Int) by omega, eq j (by omega), ← eq (j+1) hj]
    by_cases last : j+1=W
    · subst W
      cases v : cell x (j+1:Nat) with
      | true => simp [rule]
      | false => rw [edge v]
    · rw [show ((j+1:Nat):Int)+1=((j+2:Nat):Int) by omega, eq (j+2) (by omega)]

/-- The first difference produced by a fork is at the outer site. -/
theorem fork_enters {W x y : Nat} (hw : 0<W) (f : Fork W x y) :
    cell (x+1) W ≠ cell (y+1) W := by
  obtain ⟨eq,w,ne⟩ := f
  change rule (cell x _) (cell x _) (cell x _) ≠ rule (cell y _) (cell y _) (cell y _)
  rw [show (W:Int)-1=((W-1:Nat):Int) by omega, eq (W-1) (by omega), ← eq W le_rfl,w]
  cases cell y ((W-1:Nat):Int) <;> simpa [rule] using ne

private theorem repeat_until {A H P : Nat}
    (per : ∀ t ≥ A, t+P≤H → center (t+P)=center t) (n t : Nat)
    (ha : A≤t) (hh : t+n*P≤H) : center (t+n*P)=center t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc] at hh ⊢
    rw [per _ (by omega) hh,ih (by omega)]

private theorem fork_from_finite_window (P A W q : Nat)
    (hp : 0<P) (hw : 0<W) (hq : 0<q)
    (per : ∀ t ≥ A, t+P≤2*(A+2^W*(q*P)) → center (t+P)=center t) :
    ∃ x y m, A ≤ x ∧ x < y ∧ y ≤ 2*(A+2^W*(q*P)) ∧
      0 < m ∧ m ≤ 2^W ∧ y=x+m*(q*P) ∧ Fork W x y := by
  classical
  let L := q*P
  let age (a : Nat) := A+a*L
  let key (a : Fin (2^W+1)) (j : Fin W) := cell (age a) ((j.val+1:Nat):Int)
  obtain ⟨a,b,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt key (by simp)
  have ord : ∃ a b : Fin (2^W+1), a<b ∧ key a=key b := by
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨a,b,h,e⟩
    · exact ⟨b,a,h,e.symm⟩
  obtain ⟨a,b,ab,eq⟩ := ord
  have lt : a.val < b.val := ab
  have hL : 0<L := Nat.mul_pos hq hp
  have xy : age a < age b := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right lt hL) A
  have bbound := Nat.le_of_lt_succ b.isLt
  have bAge : age b ≤ A+2^W*L := Nat.add_le_add_left (Nat.mul_le_mul_right L bbound) A
  have clocks (s : Nat) (hs : s≤age b) : center (age a+s) = center (age b+s) := by
    have move (n : Nat) (hn : age n ≤ age b) : center (age n+s)=center (A+s) := by
      have idx : age n+s=A+s+(n*q)*P := by dsimp [age,L]; ring
      rw [idx]
      apply repeat_until per _ _ (by omega)
      rw [← idx]
      change age n+s≤2*(A+2^W*L)
      omega
    exact (move a (by omega)).trans (move b le_rfl).symm
  have initial : ∀ j : Nat, j ≤ W → cell (age a) j = cell (age b) j := by
    intro j hj
    cases j with
    | zero => exact clocks 0 (by omega)
    | succ j => exact congrFun eq ⟨j,by omega⟩
  have existsFork : ∃ s < age b, Fork W (age a+s) (age b+s) := by
    by_contra! no
    have held : ∀ s ≤ age b, ∀ j : Nat, j≤W → cell (age a+s) j=cell (age b+s) j := by
      intro s
      induction s with
      | zero => exact fun _ => initial
      | succ s ih =>
        intro hs
        have old := ih (by omega)
        exact strip_step old (fun white => Classical.byContradiction fun different =>
          no s (by omega) ⟨old,white,different⟩) (clocks (s+1) hs)
    apply Rule30MaskedJen.window_jen xy clocks
    intro s hs
    unfold Rule30MaskedJen.orCol
    simp only [Int.zero_add]
    exact congrArg₂ Bool.or (held s (by omega) 0 (by omega)) (held s (by omega) 1 hw)
  obtain ⟨s,hs,f⟩ := existsFork
  refine ⟨age a+s,age b+s,b.val-a.val,by dsimp [age]; omega,by omega,?_,by omega,by omega,?_,f⟩
  · change age b+s ≤ 2*(A+2^W*L); omega
  · change A+b.val*L+s=A+a.val*L+s+(b.val-a.val)*L
    rw [Nat.sub_mul]
    have := Nat.mul_le_mul_right L (Nat.le_of_lt lt)
    omega

/-- All the widths, phases and absolute age bounds are explicit. For any
multiple L of the center period, two phase-aligned observations of the entire
strip agree and receive opposite effective right inputs at its outer end. -/
theorem forced_strip_fork {T P : Nat} (hp : 0<P)
    (per : ∀ t ≥ T, center (t+P)=center t) (A W q : Nat)
    (ha : T≤A) (hw : 0<W) (hq : 0<q) :
    ∃ x y m, A ≤ x ∧ x < y ∧ y ≤ 2*(A+2^W*(q*P)) ∧
      0 < m ∧ m ≤ 2^W ∧ y=x+m*(q*P) ∧ Fork W x y := by
  exact fork_from_finite_window P A W q hp hw hq (fun t ht _ => per t (by omega))

/-- At any width, periodic external forcing cannot explain every unmasked
outer input even on a sufficiently long finite observation. -/
theorem refute_periodic_reader {T P : Nat} (hp : 0<P)
    (per : ∀ t ≥ T, center (t+P)=center t) (A W q : Nat)
    (ha : T≤A) (hw : 0<W) (hq : 0<q) (reader : Nat → Bool)
    (rep : ∀ t ≥ A, reader (t+q)=reader t) :
    ∃ t, A≤t ∧ t≤2*(A+2^W*(q*P)) ∧ cell t W=false ∧
      reader t ≠ cell t ((W:Int)+1) := by
  obtain ⟨x,y,m,hx,xy,hy,_,_,shift,eq,white,ne⟩ := forced_strip_fork hp per A W q ha hw hq
  have common : reader y=reader x := by
    rw [shift,show m*(q*P)=(m*P)*q by ring]
    exact periodic_mul rep _ _ hx
  by_cases correct : reader x=cell x ((W:Int)+1)
  · refine ⟨y,by omega,hy,(eq W le_rfl).symm.trans white,?_⟩
    rwa [common,correct]
  · exact ⟨x,hx,by omega,white,correct⟩

/-- Depth zero denotes the site immediately left of the center. -/
def FirstLeft (P t k : Nat) : Prop :=
  delta P t (-1-(k:Int)) = true ∧ ∀ j < k, delta P t (-1-(j:Int)) = false

theorem first_left_exists {P : Nat} (hp : 0<P) (t : Nat) :
    ∃ k < t+P, FirstLeft P t k := by
  classical
  have edge : delta P t (-1-((t+P-1:Nat):Int))=true := by
    rw [show -1-((t+P-1:Nat):Int) = -((t+P:Nat):Int) by omega]
    unfold delta
    rw [cell_eq_false_of_lt t _ (by omega),cell_left_edge]; rfl
  have someBit : ∃ n : Nat, delta P t (-1-(n:Int))=true := ⟨_,edge⟩
  refine ⟨Nat.find someBit,by have := Nat.find_min' someBit edge; omega,Nat.find_spec someBit,?_⟩
  intro j hj
  simpa using Nat.find_min someBit hj

private theorem copy_from_left {P t : Nat} {i : Int}
    (here : delta P t i=false) (right : delta P t (i+1)=false) :
    delta P (t+1) i=delta P t (i-1) := by simp [discrepancy_step,escape,here,right]

private theorem first_left_step {P t k : Nat} (front : FirstLeft P t (k+1))
    (c : delta P t 0=false) : FirstLeft P (t+1) k := by
  have copy (j : Nat) (hj : j≤k) : delta P (t+1) (-1-(j:Int))=delta P t (-1-((j+1:Nat):Int)) := by
    rw [copy_from_left (front.2 j (by omega)) ?_,show -1-(j:Int)-1 = -1-((j+1:Nat):Int) by omega]
    cases j with
    | zero => simpa using c
    | succ j =>
      rw [show -1-((j+1:Nat):Int)+1 = -1-(j:Int) by omega]
      exact front.2 j (by omega)
  refine ⟨(copy k le_rfl).trans front.1,fun j hj => (copy j (by omega)).trans (front.2 _ (by omega))⟩

/-- Exact travel time of a nearest left mismatch against a matched center.
No assumption on the right half is made. Only k center readings are required. -/
theorem first_arrival {P t k : Nat} (front : FirstLeft P t k)
    (c : ∀ s < k, delta P (t+s) 0=false) :
    delta P (t+k) (-1)=true ∧ ∀ j < k, delta P (t+j) (-1)=false := by
  induction k generalizing t with
  | zero => exact ⟨by simpa using front.1,by omega⟩
  | succ k ih =>
    have next := first_left_step front (by simpa using c 0 (by omega))
    have h := ih next (fun s hs => by simpa [Nat.add_assoc,Nat.add_comm 1 s] using c (s+1) (by omega))
    refine ⟨by simpa [Nat.add_assoc,Nat.add_comm 1 k] using h.1,?_⟩
    intro j hj
    cases j with
    | zero => simpa using front.2 0 (by omega)
    | succ j => simpa [Nat.add_assoc,Nat.add_comm 1 j] using h.2 j (by omega)

def whiteHit (P t : Nat) := (!center t) && delta P t 1

/-- A synchronous tail identifies the FIRST masked discrepancy on the right
with the nearest spatial lag discrepancy anywhere in the left half-row. -/
theorem depth_equals_wait {T P t k : Nat} (ht : T≤t)
    (per : ∀ s ≥ T, center (s+P)=center s) (front : FirstLeft P t k) :
    whiteHit P (t+k)=true ∧ ∀ j < k, whiteHit P (t+j)=false := by
  have z (s : Nat) (hs : T≤s) : delta P s 0=false := (xor0 _ _).mpr (per s hs).symm
  have identify (s : Nat) (hs : T≤s) : delta P s (-1)=whiteHit P s := by
    have e := discrepancy_step P s 0
    rw [z s hs,z (s+1) (by omega)] at e
    simp only [Bool.and_false,Bool.xor_false] at e
    exact (xor0 _ _).mp e.symm
  have h := first_arrival front (fun s _ => z _ (by omega))
  exact ⟨(identify _ (by omega)).symm.trans h.1,
    fun j hj => (identify _ (by omega)).symm.trans (h.2 j hj)⟩

/-- Matching a right prefix on the same center phase forces at least as
deep a matching left prefix. -/
theorem symmetric_reconstruction {x y W : Nat}
    (hc : ∀ s, s ≤ W → center (x+s)=center (y+s))
    (row : ∀ j : Nat, j≤W → cell x j=cell y j) :
    ∀ j ≤ W, cell x (-(j:Int))=cell y (-(j:Int)) := by
  have cone : ∀ s j : Nat, s+j≤W → cell (x+s) j=cell (y+s) j := by
    intro s
    induction s with
    | zero => simpa using row
    | succ s ih =>
      intro j h
      cases j with
      | zero => exact hc _ (by omega)
      | succ j =>
        change rule (cell (x+s) _) (cell (x+s) _) (cell (x+s) _) =
          rule (cell (y+s) _) (cell (y+s) _) (cell (y+s) _)
        rw [show ((j+1:Nat):Int)-1=(j:Int) by omega, show ((j+1:Nat):Int)+1=((j+2:Nat):Int) by omega,
            ih j (by omega), ih (j+1) (by omega), ih (j+2) (by omega)]
  have mask (s : Nat) (hs : s<W) : Rule30MaskedJen.orCol 0 (x+s)=Rule30MaskedJen.orCol 0 (y+s) :=
    congrArg₂ Bool.or (hc s (by omega)) (cone s 1 (by omega))
  intro j hj
  simpa using (Rule30MaskedJen.determine (i:=0) W hc mask j 0 (by omega)).1

/-- Every width has arbitrarily late phase-aligned right forks with a full
symmetric matching interval and a first-step discrepancy at its right endpoint. -/
theorem symmetric_fork {T P : Nat} (hp : 0<P)
    (per : ∀ t ≥ T, center (t+P)=center t) (A W q : Nat)
    (ha : T≤A) (hw : 0<W) (hq : 0<q) :
    ∃ x y m, A≤x ∧ x<y ∧ y≤2*(A+2^W*(q*P)) ∧ 0<m ∧ m≤2^W ∧ y=x+m*(q*P) ∧
      (∀ i : Int, -(W:Int) ≤ i → i ≤ W → cell x i=cell y i) ∧
      cell x W=false ∧ cell x ((W:Int)+1) ≠ cell y ((W:Int)+1) ∧
      cell (x+1) W ≠ cell (y+1) W := by
  obtain ⟨x,y,m,hx,xy,hy,hm,hM,shift,f⟩ := forced_strip_fork hp per A W q ha hw hq
  have clocks (s : Nat) : center (x+s)=center (y+s) := by
    rw [shift,show x+m*(q*P)+s=x+s+(m*q)*P by ring,periodic_mul per (m*q) (x+s) (by omega)]
  have left := symmetric_reconstruction (fun s _ => clocks s) f.1
  refine ⟨x,y,m,hx,xy,hy,hm,hM,shift,?_,f.2.1,f.2.2,fork_enters hw f⟩
  intro i lo hi
  cases i with
  | ofNat j =>
    change (j:Int) ≤ W at hi
    exact f.1 j (by omega)
  | negSucc j => exact left (j+1) (by omega)

/-- Unconditional finite alternative. The extra W ticks permit reconstruction
of the negative half of the common block even at the latest admissible fork. -/
theorem finite_escape_or_symmetric_fork (P A W q : Nat)
    (hp : 0<P) (hw : 0<W) (hq : 0<q) :
    (∃ t ≥ A, t+P≤2*(A+2^W*(q*P))+W ∧ center (t+P)≠center t) ∨
    ∃ x y m, A≤x ∧ x<y ∧ y≤2*(A+2^W*(q*P)) ∧ 0<m ∧ m≤2^W ∧ y=x+m*(q*P) ∧
      (∀ i : Int, -(W:Int) ≤ i → i ≤ W → cell x i=cell y i) ∧
      cell x W=false ∧ cell x ((W:Int)+1) ≠ cell y ((W:Int)+1) ∧
      cell (x+1) W ≠ cell (y+1) W := by
  classical
  by_cases h : ∃ t ≥ A, t+P≤2*(A+2^W*(q*P))+W ∧ center (t+P)≠center t
  · exact Or.inl h
  right
  push Not at h
  obtain ⟨x,y,m,hx,xy,hy,hm,hM,shift,f⟩ :=
    fork_from_finite_window P A W q hp hw hq (fun t ht hi => h t ht (by omega))
  have clocks (s : Nat) (hs : s≤W) : center (x+s)=center (y+s) := by
    have idx : y+s=x+s+(m*q)*P := by rw [shift]; ring
    rw [idx]
    exact (repeat_until h _ _ (by omega) (by rw [← idx]; omega)).symm
  have left := symmetric_reconstruction clocks f.1
  refine ⟨x,y,m,hx,xy,hy,hm,hM,shift,?_,f.2.1,f.2.2,fork_enters hw f⟩
  intro i lo hi
  cases i with
  | ofNat j =>
    change (j:Int) ≤ W at hi
    exact f.1 j (by omega)
  | negSucc j => exact left (j+1) (by omega)

/-- Interior agreement before two extremal characteristics meet. -/
def Interior (P t : Nat) (n : Int) := ∀ i : Int, -n < i → i < n → delta P t i=false

/-- Transmission weight on the fastest left-moving characteristic to the origin. -/
def ray : Nat → Nat → Bool
  | _, 0 => true
  | t, n+1 => (!cell t n) && ray (t+1) n

theorem ray_open_iff (t n : Nat) : ray t n=true ↔
    ∀ s < n, cell (t+s) ((n-1-s:Nat):Int)=false := by
  induction n generalizing t with
  | zero => simp [ray]
  | succ n ih =>
    simp only [ray,Bool.and_eq_true,Bool.not_eq_true',ih]
    constructor
    · rintro ⟨now,later⟩ s hs
      cases s with
      | zero => simpa using now
      | succ s =>
        have e := later s (by omega)
        simpa [show n-(s+1)=n-1-s by omega,Nat.add_assoc,Nat.add_comm 1 s] using e
    · intro h
      refine ⟨by simpa using h 0 (by omega),?_⟩
      intro s hs
      have e := h (s+1) (by omega)
      simpa [show n-(s+1)=n-1-s by omega,Nat.add_assoc,Nat.add_comm 1 s] using e

/-- Exact nonlinear light-cone boundary response. With an agreeing interior,
the left endpoint reaches the center with coefficient one. The right endpoint
reaches it iff every receiving cell on the inward diagonal is white. -/
theorem shell_response (P t k : Nat) (inside : Interior P t (k+1)) :
    delta P (t+(k+1)) 0 = xor (delta P t (-((k:Int)+1)))
      (delta P t ((k:Int)+1) && ray t (k+1)) := by
  induction k generalizing t with
  | zero =>
    have c := inside 0 (by omega) (by omega)
    rw [Nat.zero_add,discrepancy_step,escape,c]
    simp [ray,Bool.and_comm]
  | succ k ih =>
    have inner : Interior P (t+1) (k+1) := by
      intro i lo hi
      rw [copy_from_left (inside i (by omega) (by omega)) (inside (i+1) (by omega) (by omega))]
      exact inside _ (by omega) (by omega)
    have left := copy_from_left
      (inside (-((k:Int)+1)) (by omega) (by omega))
      (inside (-((k:Int)+1)+1) (by omega) (by omega))
    have rr := discrepancy_step P t ((k:Int)+1)
    simp only [escape,inside ((k:Int)+1-1) (by omega) (by omega),
      inside ((k:Int)+1) (by omega) (by omega),Bool.false_xor,Bool.and_false,Bool.xor_false] at rr
    rw [show t+(k+1+1)=(t+1)+(k+1) by omega,ih _ inner,left,rr]
    simp only [ray, Nat.cast_succ]
    rw [show -((k:Int)+1)-1 = -((k:Int)+1+1) by omega]
    cases cell t ((k:Int)+1) <;> cases delta P t ((k:Int)+1+1) <;> simp

/-- Necessary shell-by-shell synchronization condition at any synchronized
endpoint time. Full diagonal whiteness is necessary when both flanks differ. -/
theorem shell_constraint {P t k : Nat} (inside : Interior P t (k+1))
    (quiet : delta P (t+(k+1)) 0=false) :
    delta P t (-((k:Int)+1)) = true ↔
      delta P t ((k:Int)+1)=true ∧ ∀ s < k+1, cell (t+s) ((k-s:Nat):Int)=false := by
  rw [shell_response P t k inside,xor0] at quiet
  rw [quiet,Bool.and_eq_true,ray_open_iff]
  simp

open Rule30Realization (evol)
open Rule30EtherWallWitness
open Rule30Ether (ether)

private abbrev wallLeft := etherL 3 1
private abbrev wallRight := Rule30Ether.config 3 1 6 wsA
private abbrev wallSeed := Rule30Coupled.glue wallLeft (Rule30Ether.wordAt w1010 0) wallRight

private theorem wall_right (t : Nat) : evol wallSeed t 1 = ether 4 (t+1) := by
  have coupled := coupled_ether_wall w1010 3 1 6 aligned_1010_3 (by decide) (by decide)
    wsA wsA_mem (by decide)
  have h := Rule30Coupled.evol_glue coupled t 1
  exact h.trans (drv_col1_ether w1010 3 1 6 aligned_1010_3 (by decide) (by decide)
    wsA wsA_mem (by decide) t)

def OrbitDelta (x : Int → Bool) (t : Nat) (i : Int) := xor (evol x t i) (evol x (t+2) i)

/-- In this lag-two countermodel, the right discrepancy is always one and the
left discrepancy is one at exactly the white center ticks. -/
def CancelsAt (x : Int → Bool) (t : Nat) : Prop :=
  evol x t 0 = decide (t%2=0) ∧ OrbitDelta x t 0=false ∧
    OrbitDelta x t 1=true ∧ OrbitDelta x t (-1)= !(evol x t 0)

private theorem wall_cancels (t : Nat) : CancelsAt wallSeed t := by
  obtain ⟨_,_,centerEq⟩ := ether_wall_config w1010 3 1 6 aligned_1010_3 (by decide) (by decide)
    wsA wsA_mem (by decide)
  have c (n : Nat) : evol wallSeed n 0 = decide (n%2=0) := (centerEq n).trans (wordAt_1010 n)
  have same (n : Nat) : evol wallSeed (n+2) 0 = evol wallSeed n 0 := by rw [c,c,show (n+2)%2=n%2 by omega]
  have centerZero (n : Nat) : OrbitDelta wallSeed n 0 = false := (xor0 _ _).mpr (same n).symm
  have right : OrbitDelta wallSeed t 1=true := by
    unfold OrbitDelta
    rw [wall_right,wall_right]
    have h : ∀ r : Fin 4, xor (ether 4 (r.val+1)) (ether 4 (r.val+2+1))=true := by decide
    have eq₁ := Rule30Ether.ether_congr (j:=4) (j':=4) (φ:=t+1) (φ':=t%4+1) rfl (by omega)
    have eq₂ := Rule30Ether.ether_congr (j:=4) (j':=4) (φ:=t+2+1) (φ':=t%4+2+1) rfl (by omega)
    rw [eq₁,eq₂]
    exact h ⟨t%4,by omega⟩
  refine ⟨c t,centerZero t,right,?_⟩
  have n := centerZero (t+1)
  change xor (rule (evol wallSeed t (-1)) (evol wallSeed t 0) (evol wallSeed t 1))
    (rule (evol wallSeed (t+2) (-1)) (evol wallSeed (t+2) 0) (evol wallSeed (t+2) 1))=false at n
  rw [two_rules,← same t] at n
  change xor (evol wallSeed t 1) (evol wallSeed (t+2) 1)=true at right
  rw [right] at n
  unfold OrbitDelta
  rw [same t] at n
  simp only [Bool.xor_self,Bool.and_false,Bool.xor_false,Bool.and_true] at n
  exact (xor0 _ _).mp n

theorem right_finite_perpetual_cancellation :
    ∃ x : Int → Bool, (∀ i : Int, 19 < i → x i=false) ∧ (∀ t, CancelsAt x t) := by
  obtain ⟨_,finite,_⟩ := ether_wall_config w1010 3 1 6 aligned_1010_3 (by decide) (by decide)
    wsA wsA_mem (by decide)
  exact ⟨wallSeed,finite,wall_cancels⟩

private theorem causal {x y : Int → Bool} {a : Int} (agree : ∀ i ≥ a, x i=y i)
    (t : Nat) (i : Int) (hi : a+t ≤ i) : evol x t i=evol y t i := by
  induction t generalizing i with
  | zero => exact agree _ (by omega)
  | succ t ih =>
    change rule _ _ _ = rule _ _ _
    rw [ih (i-1) (by omega),ih i (by omega),ih (i+1) (by omega)]

/-- No bound independent of the left extent can force escape for all finite
nonzero seeds, even with the right extent fixed at nineteen. -/
theorem finite_cancellation_shadow (N : Nat) :
    ∃ x : Int → Bool, x 0=true ∧ (∀ i : Int, i < -(N:Int)-3 ∨ 19 < i → x i=false) ∧
      ∀ t ≤ N, CancelsAt x t := by
  obtain ⟨y,finite,all⟩ := right_finite_perpetual_cancellation
  let cut : Int := -(N:Int)-3
  let x : Int → Bool := fun i => if i < cut then false else y i
  have agree : ∀ i ≥ cut, x i=y i := fun i hi => by simp [x,show ¬ i < cut by omega]
  have copy (t : Nat) (ht : t≤N+2) (i : Int) (hi : -1 ≤ i) : evol x t i=evol y t i :=
    causal agree _ _ (by dsimp [cut]; omega)
  refine ⟨x,?_,?_,?_⟩
  · exact (agree 0 (by dsimp [cut]; omega)).trans (all 0).1
  · intro i outside
    rcases outside with lo|hi
    · exact ite_eq_left lo
    · exact (agree i (by dsimp [cut]; omega)).trans (finite i hi)
  · intro t ht
    have d (i : Int) (hi : -1 ≤ i) : OrbitDelta x t i=OrbitDelta y t i := by
      unfold OrbitDelta
      rw [copy t (by omega) i hi,copy (t+2) (by omega) i hi]
    unfold CancelsAt
    rw [d 0 (by decide),d 1 (by decide),d (-1) (by decide),copy t (by omega) 0 (by decide)]
    exact all t

open Rule30Submission.Structural (tick shared_aperiodic_phase)
open Rule30Equivalents.TransformsSeeds (slidingCode eventuallyPeriodic_of_slidingCode)

/-- A finite parity filter whose highest tap w occurs exactly once. -/
def tapsXor {w : Nat} (bits : Fin w → Bool) : List (Fin w) → Bool
  | [] => false
  | i::rest => xor (bits i) (tapsXor bits rest)

def readFilter {w : Nat} (taps : List (Fin w)) (b : Nat → Bool) :=
  slidingCode w (fun bits top => xor (tapsXor bits taps) top) b

private theorem aperiodic_filter {w : Nat} (taps : List (Fin w)) {b : Nat → Bool}
    (h : ¬EventuallyPeriodic b) : ¬EventuallyPeriodic (readFilter taps b) := by
  intro ep
  apply h
  apply eventuallyPeriodic_of_slidingCode (f:=fun bits top => xor (tapsXor bits taps) top) _ ep
  intro bits
  cases tapsXor bits taps <;> decide

/-- The same white phase works simultaneously for every nonzero binary
finite linear filter on either neighbor's sequence of period-block samples. -/
theorem phase_filter_obstruction {T P : Nat} (hp : 0<P)
    (per : ∀ t ≥ T, center (t+P)=center t) :
    ∃ r < P, (∀ m, center (tick T P r m)=false) ∧
      (∀ m, cell (tick T P r m) (-1)=xor (center (T+r+1)) (cell (tick T P r m) 1)) ∧
      ∀ w (taps : List (Fin w)),
        (¬EventuallyPeriodic (readFilter taps (fun m => cell (tick T P r m) (-1)))) ∧
        (¬EventuallyPeriodic (readFilter taps (fun m => cell (tick T P r m) 1))) := by
  obtain ⟨r,hr,white,_,mirror,right,left⟩ := shared_aperiodic_phase hp per
  exact ⟨r,hr,white,mirror,fun _ taps => ⟨aperiodic_filter taps left,aperiodic_filter taps right⟩⟩

/-- Each positive multiple of the proposed period carries identical,
nonperiodic discrepancy streams on the two flanks at one common white phase. -/
theorem every_lag_synchronized {T P : Nat} (hp : 0<P)
    (per : ∀ t ≥ T, center (t+P)=center t) :
    ∃ r < P, (∀ m, center (tick T P r m)=false) ∧ ∀ q, 0<q →
      (∀ m, delta (q*P) (tick T P r m) (-1)=delta (q*P) (tick T P r m) 1) ∧
      ¬EventuallyPeriodic (fun m => delta (q*P) (tick T P r m) 1) := by
  obtain ⟨r,hr,white,mir,filters⟩ := phase_filter_obstruction hp per
  refine ⟨r,hr,white,fun q hq => ?_⟩
  have advance (m : Nat) : tick T P r m+q*P=tick T P r (m+q) := by unfold tick; ring
  constructor
  · intro m
    unfold delta
    rw [advance,mir,mir]
    cases center (T+r+1) <;> simp
  · have bad := (filters q [⟨0,hq⟩]).2
    apply fun ep => bad ?_
    change EventuallyPeriodic (fun m => xor (xor (cell (tick T P r (m+0)) 1) false) (cell (tick T P r (m+q)) 1))
    simpa [delta,advance] using ep

/-- Direct finite check of a cancellation in the actual singleton orbit. -/
theorem singleton_local_cancellation :
    center 6=false ∧ delta 4 6 0=false ∧ delta 4 6 (-1)=true ∧
      delta 4 6 1=true ∧ delta 4 7 0=false := by decide

/-- For a candidate trace begun at age T, the entire right half is fixed
to the actual age-T singleton row. Negative sites are recovered from the trace. -/
def rebuilt (T : Nat) (b : Nat → Bool) := Rule30Realization.conf (cell T) b

private theorem restart (T n : Nat) (i : Int) : evol (cell T) n i=cell (T+n) i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_succ]
    change rule _ _ _ = rule _ _ _
    rw [ih (i-1),ih i,ih (i+1)]
    rfl

private theorem actual_rebuilt (T : Nat) :
    rebuilt T (fun n => center (T+n)) = cell T := by
  apply Rule30Realization.unique (Rule30Realization.realize _ _).1
  intro n
  rw [(Rule30Realization.realize _ _).2, restart]
  rfl

/-- Once the right halves coincide, the rightmost difference runs at
speed +1 forever, irrespective of everything to its left. -/
theorem ballistic_difference {x y : Int → Bool} {p : Int}
    (split : x p ≠ y p) (agree : ∀ j : Int, p < j → x j=y j) (n : Nat) :
    evol x n (p+n) ≠ evol y n (p+n) ∧
    ∀ j : Int, p+n < j → evol x n j=evol y n j := by
  induction n with
  | zero => simpa [evol] using And.intro split agree
  | succ n ih =>
    constructor
    · change rule (evol x n _) (evol x n _) (evol x n _) ≠ rule (evol y n _) (evol y n _) (evol y n _)
      rw [show p+((n+1:Nat):Int)-1=p+n by omega,ih.2 (p+((n+1:Nat):Int)) (by omega),ih.2 (p+((n+1:Nat):Int)+1) (by omega)]
      have h (a b c d : Bool) (ne : a≠b) : rule a c d ≠ rule b c d := by
        cases a <;> cases b <;> cases c <;> cases d <;> simp_all [rule]
      exact h _ _ _ _ ih.1
    · intro j hj
      change rule (evol x n _) (evol x n _) (evol x n _) = rule (evol y n _) (evol y n _) (evol y n _)
      rw [ih.2 (j-1) (by omega),ih.2 j (by omega),ih.2 (j+1) (by omega)]

/-- Exact finite left-half inversion at any actual age. Only the first n+1
trace readings are needed for the first n+1 positions. -/
theorem rebuilt_prefix_iff (T n : Nat) (b : Nat → Bool) :
    (∀ k ≤ n, rebuilt T b (-(k:Int))=cell T (-(k:Int))) ↔
    ∀ k ≤ n, b k=center (T+k) := by
  constructor
  · intro row k hk
    rw [← (Rule30Realization.realize (cell T) b).2 k]
    change evol (rebuilt T b) k 0 = center (T+k)
    rw [← show evol (cell T) k 0 = center (T+k) from restart T k 0]
    apply causal (a:=-(n:Int)) _ _ _ (by omega)
    intro j hj
    by_cases pos : 1≤j
    · exact (Rule30Realization.realize _ _).1 _ pos
    · have e : -(((-j).toNat:Nat):Int)=j := by omega
      rw [← e]
      exact row _ (by omega)
  · intro hist k hk
    rw [← congrFun (actual_rebuilt T) (-(k:Int))]
    unfold rebuilt Rule30Realization.conf
    simp only [show ¬ 1 ≤ -(k:Int) by omega,neg_neg,Int.toNat_natCast]
    exact Rule30Realization.lc_congr _ k 0 (fun s hs => hist s (by omega))

/-- After surviving T+1 center readings starting at T, a candidate already has
the entire actual row on [-T,infinity). The precise remaining obstruction is a
single black cell to the LEFT of the moving seed boundary. -/
theorem exterior_black_iff {T : Nat} {b : Nat → Bool}
    (screen : ∀ k ≤ T, b k=center (T+k)) :
    (∃ k > T, rebuilt T b (-(k:Int))=true) ↔ ∃ n, b n ≠ center (T+n) := by
  constructor
  · rintro ⟨k,hk,black⟩
    by_contra! all
    have eq := (rebuilt_prefix_iff T k b).mpr (fun j _ => all j) k le_rfl
    rw [black,cell_eq_false_of_lt T _ (by omega)] at eq
    contradiction
  · rintro ⟨n,ne⟩
    by_contra! no
    apply ne
    apply (rebuilt_prefix_iff T n b).mp _ n le_rfl
    intro k _
    by_cases hk : k≤T
    · exact (rebuilt_prefix_iff T T b).mpr screen k hk
    · rw [cell_eq_false_of_lt T _ (by omega)]
      simpa using no k (by omega)

/-- Given the finite screening test, the least extra black depth equals the
first bad tick. Its discrepancy remains visible on an infinite diagonal. -/
theorem first_exterior_record {T k : Nat} {b : Nat → Bool} (hk : T<k)
    (screen : ∀ j ≤ T, b j=center (T+j))
    (black : rebuilt T b (-(k:Int))=true)
    (first : ∀ j, T<j → j<k → rebuilt T b (-(j:Int))=false) :
    (∀ j < k, b j=center (T+j)) ∧ b k≠center (T+k) ∧
    ∀ n, evol (rebuilt T b) n ((n:Int)-k) ≠ cell (T+n) ((n:Int)-k) := by
  have agree (i : Int) (hi : -(k:Int) < i) : rebuilt T b i=cell T i := by
    by_cases pos : 1 ≤ i
    · exact (Rule30Realization.realize _ _).1 _ pos
    · let j := (-i).toNat
      have idx : i= -(j:Int) := by dsimp [j]; omega
      rw [idx]
      by_cases small : j≤T
      · exact (rebuilt_prefix_iff T T b).mpr screen _ small
      · rw [first j (by omega) (by dsimp [j]; omega),cell_eq_false_of_lt T _ (by omega)]
  have recDiag (n : Nat) : evol (rebuilt T b) n ((n:Int)-k) ≠ cell (T+n) ((n:Int)-k) := by
    have e := (ballistic_difference (x:=rebuilt T b) (y:=cell T) (p:=-(k:Int))
      (by rw [black,cell_eq_false_of_lt T _ (by omega)]; decide) agree n).1
    simpa only [show -(k:Int)+n=n-k by omega,restart] using e
  refine ⟨fun j hj => (rebuilt_prefix_iff T j b).mp (fun l hl => agree _ (by omega)) j le_rfl,?_,recDiag⟩
  have e := recDiag k
  rw [Int.sub_self, rebuilt, (Rule30Realization.realize _ _).2] at e
  exact e

/-- Exact single-seed exterior formulation with a purely periodic trial word
at the actual starting age, uniformly over all positive periods and ages. -/
theorem problem1_iff_black_outside_edge : Problem1 ↔
    ∀ T P : Nat, 0<P → ∀ b : Nat → Bool, (∀ n, b (n+P)=b n) →
      (∀ k ≤ T, b k=center (T+k)) → ∃ k > T, rebuilt T b (-(k:Int))=true := by
  constructor
  · intro goal T P hp b cyc screen
    apply (exterior_black_iff screen).mpr
    by_contra! all
    apply goal
    refine ⟨T,P,hp,fun t ht => ?_⟩
    have eq := cyc (t-T)
    rw [all,all,show T+(t-T+P)=t+P by omega,show T+(t-T)=t by omega] at eq
    exact eq
  · intro all ⟨T,P,hp,per⟩
    let b := fun k => center (T+k)
    have cyc (k : Nat) : b (k+P)=b k := by
      change center (T+(k+P))=center (T+k)
      rw [← Nat.add_assoc,per (T+k) (by omega)]
    obtain ⟨n,ne⟩ := (exterior_black_iff (T:=T) (b:=b) (fun _ _ => rfl)).mp
      (all T P hp b cyc (fun _ _ => rfl))
    exact ne rfl

/-- At absolute ages divisible by the actual right diagonal's period, the
first extra ancestor is black in the rebuilt evolution and white in the
singleton evolution at the same moving site. -/
theorem dyadic_record {T k : Nat} {b : Nat → Bool} (hk : T<k)
    (screen : ∀ j ≤ T, b j=center (T+j))
    (black : rebuilt T b (-(k:Int))=true)
    (first : ∀ j, T<j → j<k → rebuilt T b (-(j:Int))=false)
    (n : Nat) (sample : 2^(T+k) ∣ T+n) :
    cell (T+n) ((n:Int)-k)=false ∧ evol (rebuilt T b) n ((n:Int)-k)=true := by
  have ne := (first_exterior_record hk screen black first).2.2 n
  have h0 : Rule30Diagonals.R (T+k) 0=false := by
    simp [Rule30Diagonals.R,cell]; omega
  obtain ⟨m,hm⟩ := sample
  have e := periodic_mul (T:=0) (f:=Rule30Diagonals.R (T+k))
    (fun s _ => Rule30Diagonals.R_periodic (T+k) s) m 0 le_rfl
  simp only [Nat.zero_add,h0] at e
  have eq : cell (T+n) ((n:Int)-k)=false := by
    have idx : T+n=m*2^(T+k) := by rw [hm,Nat.mul_comm]
    rw [← idx] at e
    simpa [Rule30Diagonals.R,show ((T+n:Nat):Int)-(T+k:Nat)=(n:Int)-k by omega] using e
  exact ⟨eq,by rw [eq] at ne; simpa using ne⟩

/-- The alternating trace reconstructed with the singleton's exact right half.
Its left extent is unrestricted. -/
def emptyRightAlt := rebuilt 0 Rule30PeriodTwoCoupled.altCol

theorem empty_right_ancestry :
    (∀ i : Int, 0 ≤ i → emptyRightAlt i=Rule30Realization.seed i) ∧
    emptyRightAlt (-1)=true ∧
    (∀ t, evol emptyRightAlt t 0=Rule30PeriodTwoCoupled.altCol t) ∧
    ∀ n, evol emptyRightAlt n ((n:Int)-1) ≠ cell n ((n:Int)-1) := by
  have trace := (Rule30Realization.realize (cell 0) Rule30PeriodTwoCoupled.altCol).2
  refine ⟨?_,by decide,trace,?_⟩
  · intro i hi
    by_cases z : i=0
    · subst i; decide
    · exact (Rule30Realization.realize _ _).1 _ (by omega)
  · intro n
    have e := first_exterior_record (T:=0) (k:=1) (b:=Rule30PeriodTwoCoupled.altCol)
      (by decide) (by intro j hj; cases j with | zero => rfl | succ j => omega) (by decide)
      (by intro j hj h; omega)
    simpa [emptyRightAlt] using e.2.2 n

/-- On this exact empty-right countermodel, in every five consecutive
white-phase samples after sample 146 there is a pair of successive white
ticks at which both flanks flip at lag two while the center stays synchronized. -/
theorem empty_right_recurring_cancellation (a : Nat) (ha : 146 ≤ a) :
    ∃ s, a≤s ∧ s≤a+4 ∧ evol emptyRightAlt (2*s+1) 0=false ∧
      OrbitDelta emptyRightAlt (2*s+1) 0=false ∧
      OrbitDelta emptyRightAlt (2*s+1) (-1)=true ∧ OrbitDelta emptyRightAlt (2*s+1) 1=true := by
  obtain ⟨right,_,trace,_⟩ := empty_right_ancestry
  obtain ⟨s,hs,hi,lo,on⟩ := Rule30GateTrap.u_empty_black_within (a+4-146)
  have off : Rule30PeriodTwoSideways.u Rule30PeriodTwoSideways.empty (s+1)=false :=
    (Rule30GateTrap.u_empty_gaps s hs on).elim And.left And.left
  have read (m : Nat) : evol emptyRightAlt (2*m+1) 1 =
      Rule30PeriodTwoSideways.u Rule30PeriodTwoSideways.empty m := by
    refine (Rule30PeriodTwoSideways.right_is_drv emptyRightAlt trace (2*m+1) 1).symm.trans ?_
    apply Rule30PeriodTwoSideways.drv_congr
    intro j hj
    rw [right _ (by omega)]
    simp [Rule30Realization.seed,Rule30PeriodTwoSideways.empty,show j≠0 by omega]
  have l := Rule30PeriodTwoSideways.col_m1_odd emptyRightAlt trace
  have now := trace (2*s+1)
  have later := trace (2*(s+1)+1)
  rw [Rule30PeriodTwoSideways.altCol_odd] at now later
  refine ⟨s,by omega,by omega,now,?_,?_,?_⟩ <;>
    unfold OrbitDelta <;> rw [show 2*s+1+2=2*(s+1)+1 by omega]
  · rw [now,later]; rfl
  · rw [l,l,read,read,on,off]; rfl
  · rw [read,read,on,off]; rfl

/-- This input can be computed solely from the proposed center and the
right side of the actual row at T. -/
def candidateMask (T : Nat) (b : Nat → Bool) (n : Nat) : Bool :=
  b n || Rule30Realization.rh (cell T) b n 1

private theorem candidate_values (T n : Nat) (b : Nat → Bool) :
    evol (rebuilt T b) n 0=b n ∧
    Rule30FiniteMaskedJen.orCol (rebuilt T b) 0 n=candidateMask T b n := by
  refine ⟨(Rule30Realization.realize _ _).2 n,?_⟩
  unfold Rule30FiniteMaskedJen.orCol candidateMask rebuilt
  rw [(Rule30Realization.realize _ _).2, Rule30Realization.evol_conf]
  rfl

/-- Finite extraction of an extra ancestral black cell. If the candidate copies
both observable windows, every tested blank band (M,M+2y] is impossible.
The bit at depth T in the mandatory prefix supplies the left-edge anchor. -/
theorem repeat_forces_exterior_band {T M x y : Nat} (b : Nat → Bool)
    (screen : ∀ j ≤ T, b j=center (T+j)) (hM : T≤M) (xy : x<y)
    (hc : ∀ s ≤ M+y, b (x+s)=b (y+s))
    (hm : ∀ s < M+y, candidateMask T b (x+s)=candidateMask T b (y+s)) :
    ∃ k, M<k ∧ k≤M+2*y ∧ rebuilt T b (-(k:Int))=true := by
  classical
  by_contra! no
  let z : Int → Bool := fun i => if i < -(M:Int) then false else rebuilt T b i
  have trunc (i : Int) (hi : -(M:Int) ≤ i) : z i=rebuilt T b i := by simp [z,show ¬i < -(M:Int) by omega]
  have outside (i : Int) (hi : i < -(M:Int)) : z i=false := ite_eq_left hi
  have anchor : z (-(T:Int))=true :=
    (trunc _ (by omega)).trans (((rebuilt_prefix_iff T T b).mpr screen T le_rfl).trans (cell_left_edge T))
  have fin : Rule30PeriodTwoSideways.FinConfig z := by
    refine ⟨M,fun i hi => ?_⟩
    rcases (show i < -(M:Int) ∨ (M:Int) < i by omega) with h|h
    · exact outside _ h
    · rw [trunc _ (by omega), rebuilt, (Rule30Realization.realize (cell T) b).1 i (by omega)]
      exact Rule30Diagonals.cell_eq_false_of_gt T _ (by omega)
  obtain ⟨lo,black,left⟩ := Rule30FiniteConfigs.exists_leftmost fin ⟨_,anchor⟩
  have bot : -(M:Int)≤lo := by
    by_contra! low
    rw [outside lo low] at black
    contradiction
  have top : lo ≤ -(T:Int) := by
    by_contra! high
    rw [left _ high] at anchor
    contradiction
  have initial (i : Int) (hi : -((M+2*y:Nat):Int) ≤ i) : z i=rebuilt T b i := by
    by_cases h : -(M:Int) ≤ i
    · exact trunc i h
    · rw [outside _ (by omega)]
      let j := (-i).toNat
      have idx : i= -(j:Int) := by dsimp [j]; omega
      rw [idx]
      exact (show rebuilt T b (-(j:Int))=false by simpa using no j (by dsimp [j]; omega) (by dsimp [j]; omega)).symm
  have copy (n : Nat) (hn : n≤M+2*y) (i : Int) (hi : 0 ≤ i) :
      evol z n i=evol (rebuilt T b) n i := causal initial n i (by omega)
  let d := ((y:Int)-lo).toNat
  have hd : d≤M+y := by dsimp [d]; omega
  apply Rule30FiniteMaskedJen.window_jen_col black left (i:=0) d xy (by dsimp [d]; omega)
  · intro s hs
    rw [copy _ (by omega) 0 le_rfl,copy (y+s) (by omega) 0 le_rfl,
      (candidate_values T (x+s) b).1,(candidate_values T (y+s) b).1,hc s (by omega)]
  · intro s hs
    have same (n : Nat) (hn : n≤M+2*y) : Rule30FiniteMaskedJen.orCol z 0 n=candidateMask T b n :=
      (congrArg₂ Bool.or (copy n hn 0 le_rfl) (copy n hn 1 (by decide))).trans (candidate_values T n b).2
    rw [same _ (by omega),same _ (by omega),hm s (by omega)]

/-- If the right-driven mask is eventually periodic, the reconstructed left
half has bounded gaps of black cells. One common pair of ages works at ALL depths. -/
theorem bounded_gaps_from_periodic_mask {T : Nat} (b : Nat → Bool)
    (screen : ∀ j ≤ T, b j=center (T+j)) (hb : EventuallyPeriodic b)
    (hm : EventuallyPeriodic (candidateMask T b)) :
    ∃ B Q, 0<Q ∧ ∀ M ≥ T, ∃ k, M<k ∧ k≤M+2*(B+Q) ∧ rebuilt T b (-(k:Int))=true := by
  obtain ⟨B,Q,hq,cb,cm⟩ := common_period hb hm
  refine ⟨B,Q,hq,fun M hM => repeat_forces_exterior_band (x:=B) (y:=B+Q) b screen hM (by omega) ?_ ?_⟩
  · intro s _
    simpa [Nat.add_right_comm B Q s] using (cb (B+s) (by omega)).symm
  · intro s _
    simpa [Nat.add_right_comm B Q s] using (cm (B+s) (by omega)).symm

/-- Any prescribed first exterior depth k can occur for a purely periodic
candidate, even when it is tested at a specified genuine singleton age T. -/
theorem prescribed_exterior_depth (T k : Nat) (hk : T<k) :
    ∃ b : Nat → Bool, (∀ n, b (n+(k+1))=b n) ∧
      (∀ j < k, rebuilt T b (-(j:Int))=cell T (-(j:Int))) ∧
      rebuilt T b (-(k:Int))=true ∧ b k≠center (T+k) := by
  let b := fun n => let r := n%(k+1)
                    if r=k then !center (T+r) else center (T+r)
  have earlier (j : Nat) (hj : j<k) : b j=center (T+j) := by
    simp [b,Nat.mod_eq_of_lt (by omega : j<k+1),show j≠k by omega]
  have ne : b k≠center (T+k) := by simp [b,Nat.mod_eq_of_lt (by omega : k<k+1)]
  have prefixEq (j : Nat) (hj : j<k) : rebuilt T b (-(j:Int))=cell T (-(j:Int)) :=
    (rebuilt_prefix_iff T j b).mpr (fun s hs => earlier s (by omega)) j le_rfl
  refine ⟨b,fun n => by simp [b],prefixEq,?_,ne⟩
  cases e : rebuilt T b (-(k:Int)) with
  | true => rfl
  | false =>
    exfalso
    apply ne
    apply (rebuilt_prefix_iff T k b).mp _ k le_rfl
    intro j hj
    rcases Nat.lt_or_eq_of_le hj with h|rfl
    · exact prefixEq j h
    · rw [e,cell_eq_false_of_lt T _ (by omega)]

end Rule30Submission.Sync
