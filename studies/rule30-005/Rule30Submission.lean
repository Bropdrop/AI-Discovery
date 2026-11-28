import Ruliology.CellularAutomata.Rule30Prize
import Ruliology.CellularAutomata.Rule30CenterRuns
import Ruliology.CellularAutomata.Rule30ControlledResponse
import Ruliology.CellularAutomata.Rule30FiniteDiagonals

namespace Rule30Submission.AncestralRigidity
open Ruliology.CellularAutomata Rule30Realization Rule30FiniteDiagonals Rule30FiniteConfigs

/-- The first n cells counted leftward from the moving right-hand bound. -/
def Agree (x : Int → Bool) (hi : Int) (n a b : Nat) :=
  ∀ j, j < n → Rd x hi j a = Rd x hi j b

private theorem xor_cancel {a b c : Bool} (h : xor a c = xor b c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

theorem rewind_one {x : Int → Bool} {hi : Int} (hr : ∀ p, hi < p → x p = false)
    {n a b : Nat} (h : Agree x hi n (a+1) (b+1)) : Agree x hi n a b := by
  intro j hj
  induction j using Nat.strongRecOn with
  | ind j ih =>
    have e := h j hj
    match j with
    | 0 => simpa only [Rd_zero_succ hr] using e
    | 1 =>
      rw [Rd_one_succ hr, Rd_one_succ hr, ih 0 (by decide) (by omega)] at e
      exact xor_cancel e
    | k+2 =>
      rw [Rd_step, Rd_step, ih (k+1) (by omega) (by omega), ih k (by omega) (by omega)] at e
      exact xor_cancel e

private theorem rewind {x : Int → Bool} {hi : Int} (hr : ∀ p, hi < p → x p = false)
    (a d n : Nat) (h : Agree x hi n a (d+a)) : Agree x hi n 0 d := by
  induction a with
  | zero => simpa using h
  | succ a ih => exact ih (rewind_one hr h)

/-- Every pair of ages d apart differs within a fixed right-edge window,
independently of the first age. Here hi need only be an upper support bound. -/
theorem edge_clock {x : Int → Bool} {lo hi : Int} (hl : x lo = true)
    (hz : ∀ p, p < lo → x p = false) (hr : ∀ p, hi < p → x p = false)
    {a d n : Nat} (hd : 0 < d) (hw : (hi-lo).toNat + 2*d < n) :
    ¬ Agree x hi n a (a+d) := by
  intro e
  have bounds : lo ≤ hi := by
    apply Classical.byContradiction
    intro h
    have := hr lo (by omega)
    simp_all
  let j := (hi-lo).toNat + 2*d
  have h := rewind hr a d n (by simpa [Nat.add_comm] using e) j hw
  unfold Rd at h
  have left : hi + (d:Int) - j = lo - d := by dsimp [j]; omega
  rw [left, evol_left_edge hl hz] at h
  have white := hz (hi + (0:Nat) - j) (by dsimp [j]; omega)
  change x _ = true at h
  simp_all

/-- An injective encoding of a prefix into the interval [0, 2^n). -/
def code (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => 2 * code f n + (if f n then 1 else 0)

private theorem code_lt (f : Nat → Bool) (n : Nat) : code f n < 2^n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => simp only [code, Nat.pow_succ]; split <;> omega

private theorem code_agree {f g : Nat → Bool} {n : Nat} (e : code f n = code g n) :
    ∀ j, j<n → f j = g j := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [code] at e
    cases hf : f n <;> cases hg : g n <;> simp [hf,hg] at e <;> intro j hj
    all_goals first | omega | (by_cases h : j=n; subst j; simp_all; exact ih (by omega) j (by omega))

/-- Number of hits in a consecutive interval of sample indices. -/
noncomputable def hits (p : Nat → Prop) (a n : Nat) : Nat := by
  classical exact (List.range' a n).countP (fun i => decide (p i))

private theorem hits_add (p : Nat → Prop) (a n m : Nat) :
    hits p a (n+m) = hits p a n + hits p (a+n) m := by
  classical simp only [hits, ← List.range'_append_1, List.countP_append]

/-- At any requested reciprocal tolerance, one block length works for all
starting points. Tiling proves zero upper Banach density. -/
def Rare (p : Nat → Prop) : Prop :=
  ∀ m, 0 < m → ∃ N, 0 < N ∧ ∀ a, hits p a N * m ≤ N

private theorem repeat_bound {p : Nat → Prop} {n m : Nat}
    (h : ∀ a, hits p a n * m ≤ n) (k a : Nat) : hits p a (k*n) * m ≤ k*n := by
  induction k generalizing a with
  | zero => simp [hits]
  | succ k ih =>
    rw [Nat.succ_mul, hits_add, Nat.add_mul]
    exact Nat.add_le_add (ih a) (h _)

private theorem hits_mono {p q : Nat → Prop} (h : ∀ i, p i → q i) (a n : Nat) :
    hits p a n ≤ hits q a n := by
  classical
  apply List.countP_mono_left
  intro i _ hi
  simpa using h i (of_decide_eq_true hi)

private theorem hits_union {p q r : Nat → Prop} (h : ∀ i, p i → q i ∨ r i) (a n : Nat) :
    hits p a n ≤ hits q a n + hits r a n := by
  classical
  unfold hits
  induction List.range' a n with
  | nil => simp
  | cons i xs ih =>
    have hi := h i
    by_cases hp : p i <;> by_cases hq : q i <;> by_cases hr : r i <;>
      simp_all <;> omega

/-- At most 2^L distinct early prefixes can precede a white block [L,W).
The moving left edge makes all W-bit states in any M consecutive samples different. -/
theorem white_block_packing {x : Int → Bool} {lo hi : Int} (hl : x lo = true)
    (hz : ∀ p, p < lo → x p = false) (hr : ∀ p, hi < p → x p = false)
    (T P L M W a : Nat) (hp : 0<P) (hw : (hi-lo).toNat + 2*(M*P) < W) :
    hits (fun i => ∀ j, L≤j → j<W → Rd x hi j (T+i*P)=false) a M ≤ 2^L := by
  classical
  let f := fun i j => Rd x hi j (T+i*P)
  let blank := fun i => ∀ j, L≤j → j<W → f i j=false
  let s := (List.range' a M).filter (fun i => decide (blank i))
  let g := fun i => code (f i) L
  have ordered (i j : Nat) (si : i ∈ s) (sj : j ∈ s) (lt : i<j) : g i ≠ g j := by
    intro eq
    obtain ⟨ri,bi⟩ := List.mem_filter.mp si
    obtain ⟨rj,bj⟩ := List.mem_filter.mp sj
    have ri' := List.mem_range'_1.mp ri
    have rj' := List.mem_range'_1.mp rj
    have hd : 0 < (j-i)*P := Nat.mul_pos (by omega) hp
    have ub := Nat.mul_le_mul_right P (show j-i ≤ M by omega)
    have times : T+i*P + (j-i)*P = T+j*P := by
      rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (Nat.le_of_lt lt)]
    apply edge_clock hl hz hr (a:=T+i*P) hd (by omega : (hi-lo).toNat+2*((j-i)*P)<W)
    rw [times]
    intro k hk
    by_cases h : k<L
    · exact code_agree eq k h
    · exact ((of_decide_eq_true bi) k (by omega) hk).trans ((of_decide_eq_true bj) k (by omega) hk).symm
  have nd : (s.map g).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem (l:=s) (R:=(· ≠ ·))
    · intro i j si sj ne eq
      rcases Nat.lt_or_gt_of_ne ne with lt|gt
      · exact ordered i j si sj lt eq
      · exact ordered j i sj si gt eq.symm
    · exact List.Pairwise.filter _ (List.nodup_range' (s:=a) (n:=M))
  have incl : s.map g ⊆ List.range (2^L) := by
    intro k hk
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hk
    exact List.mem_range.mpr (code_lt _ _)
  have count := nd.length_le_of_subset incl
  simpa [hits,List.countP_eq_length_filter,s,g,blank,f] using count

/-- k strictly increasing occupied offsets, all at least L. -/
def Many (f : Nat → Bool) : Nat → Nat → Prop
  | 0, _ => True
  | k+1, L => ∃ j, L≤j ∧ f j=true ∧ Many f k (j+1)

private theorem many_mono {f : Nat → Bool} {k L W : Nat} (h : L≤W) (e : Many f k W) :
    Many f k L := by
  cases k with
  | zero => trivial
  | succ k =>
    obtain ⟨j,hj,bit,tail⟩ := e
    exact ⟨j,Nat.le_trans h hj,bit,tail⟩

/-- Along every arithmetic progression, times with at most k occupied
offsets beyond L have zero upper Banach density, even for two-sided seeds. -/
theorem low_population_rare {x : Int → Bool} {lo hi : Int} (hl : x lo = true)
    (hz : ∀ p, p < lo → x p = false) (hr : ∀ p, hi < p → x p = false)
    (T P : Nat) (hp : 0<P) (k L : Nat) :
    Rare (fun i => ¬ Many (fun j => Rd x hi j (T+i*P)) (k+1) L) := by
  classical
  let f := fun i j => Rd x hi j (T+i*P)
  induction k generalizing L with
  | zero =>
    intro m hm
    let M := 2^L*m
    let W := (hi-lo).toNat+2*(M*P)+1
    refine ⟨M,Nat.mul_pos (by exact Nat.two_pow_pos _) hm,fun a => ?_⟩
    have sub : hits (fun i => ¬Many (f i) 1 L) a M ≤
        hits (fun i => ∀ j, L≤j → j<W → f i j=false) a M := by
      apply hits_mono
      intro i e j hj _
      cases h : f i j with
      | false => rfl
      | true => exact False.elim (e ⟨j,hj,h,trivial⟩)
    exact Nat.mul_le_mul_right m (Nat.le_trans sub (white_block_packing hl hz hr T P L M W a hp (by omega)))
  | succ k ih =>
    intro m hm
    let M := 2^L*(2*m)
    let W := (hi-lo).toNat+2*(M*P)+1
    let blank := fun i => ∀ j, L≤j → j<W → f i j=false
    let tail := fun i => ¬Many (f i) (k+1) W
    have blankbound (a : Nat) : hits blank a M * (2*m) ≤ M :=
      Nat.mul_le_mul_right _ (white_block_packing hl hz hr T P L M W a hp (by omega))
    obtain ⟨b,hb,bt⟩ := ih W (2*m) (by omega)
    refine ⟨b*M,Nat.mul_pos hb (Nat.mul_pos (Nat.two_pow_pos _) (by omega)),fun a => ?_⟩
    have sub : ∀ i, ¬Many (f i) (k+2) L → blank i ∨ tail i := by
      intro i low
      by_cases yes : blank i
      · exact Or.inl yes
      · right
        intro many
        have black : ∃ j, L≤j ∧ j<W ∧ f i j=true := by
          apply Classical.byContradiction
          intro no
          apply yes
          intro j hj hw
          cases h : f i j with
          | false => rfl
          | true => exact (no ⟨j,hj,hw,h⟩).elim
        obtain ⟨j,hj,hw,bit⟩ := black
        exact low ⟨j,hj,bit,many_mono hw many⟩
    have c := Nat.mul_le_mul_right m (hits_union sub a (b*M))
    have e := repeat_bound blankbound b a
    have g : hits tail a (b*M) * (2*m) ≤ b*M := by
      rw [Nat.mul_comm b M]; exact repeat_bound bt M a
    rw [Nat.add_mul] at c
    rw [← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc] at e g
    change hits (fun i => ¬Many (f i) (k+2) L) a (b*M) * m ≤ b*M
    omega

/-- Convert the common block certificate into an estimate for *all*
sufficiently long intervals, uniformly in their starting index. -/
theorem rare_all_long {p : Nat → Prop} (h : Rare p) (m : Nat) (hm : 0<m) :
    ∃ B, ∀ n, B≤n → ∀ a, hits p a n * m ≤ n := by
  obtain ⟨w,hw,block⟩ := h (2*m) (by omega)
  refine ⟨(2*m)*w,fun n hn a => ?_⟩
  let q := n/w
  let r := n%w
  have decomp : q*w+r=n := by
    simpa [q,r,Nat.add_comm,Nat.mul_comm] using Nat.mod_add_div n w
  have full := repeat_bound block q a
  have rem : hits p (a+q*w) r ≤ r := by
    simpa [hits] using (List.countP_le_length (p:=fun i => @decide (p i) (Classical.propDecidable _))
      (l:=List.range' (a+q*w) r))
  have rr : r≤w := Nat.le_of_lt (Nat.mod_lt n hw)
  have small := Nat.mul_le_mul_right (2*m) (Nat.le_trans rem rr)
  rw [Nat.mul_comm (2*m) w] at hn
  rw [← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc] at full small
  rw [← decomp, hits_add, Nat.add_mul]
  omega

theorem population_density_zero {x : Int → Bool} {lo hi : Int} (hl : x lo = true)
    (hz : ∀ p, p < lo → x p = false) (hr : ∀ p, hi < p → x p = false)
    (T P : Nat) (hp : 0<P) (k L m : Nat) (hm : 0<m) :
    ∃ B, ∀ n, B≤n → ∀ a,
      hits (fun i => ¬ Many (fun j => Rd x hi j (T+i*P)) (k+1) L) a n * m ≤ n :=
  rare_all_long (low_population_rare hl hz hr T P hp k L) m hm

def line (s : List Int) (i : Int) := s.contains i
def trace (x : Int → Bool) (t : Nat) := evol x t 0
def shift (b : Nat → Bool) (t : Nat) := b (t+1)

/-- Duplicate sites can be dropped, so the least budget counts black sites. -/
def Budget (b : Nat → Bool) (k : Nat) : Prop :=
  ∃ s : List Int, s.length ≤ k ∧ trace (line s) = b

def IsCost (b : Nat → Bool) (k : Nat) : Prop :=
  Budget b k ∧ ∀ j, j<k → ¬Budget b j

private theorem cone {x y : Int → Bool} (t : Nat) (i : Int)
    (agree : ∀ p, i-t≤p → p≤i+t → x p=y p) : evol x t i = evol y t i := by
  induction t generalizing i with
  | zero => exact agree i (by omega) (by omega)
  | succ t ih =>
    unfold evol
    rw [ih (i-1) (fun p a b => agree _ (by omega) (by omega)),
        ih i (fun p a b => agree _ (by omega) (by omega)),
        ih (i+1) (fun p a b => agree _ (by omega) (by omega))]

private theorem restart (x : Int → Bool) (a b : Nat) (i : Int) :
    evol (evol x a) b i = evol x (a+b) i := by
  induction b generalizing i with
  | zero => rfl
  | succ b ih => unfold evol; rw [ih,ih,ih]; rfl

/-- All sublists of a fixed finite observation cone. -/
private def choices : List Int → List (List Int)
  | [] => [[]]
  | i::is => let rest := choices is; rest ++ rest.map (i :: ·)

private theorem filtered_choice (s : List Int) (b : Int → Bool) : s.filter b ∈ choices s := by
  induction s with
  | nil => simp [choices]
  | cons i is ih =>
    cases e : b i <;> simp [choices,e,ih]

private def sample (s : List Int) (N : Nat) :=
  (List.range (N+1)).map (trace (line s))

private theorem cost_certificate (s box : List Int) (N k : Nat)
    (nd : box.Nodup) (cover : ∀ i : Int, - (N:Int) ≤ i → i≤N → i ∈ box)
    (check : (choices box).all (fun w => decide (k<w.length) || decide (sample w N ≠ sample s N)) = true) :
    ¬Budget (trace (line s)) k := by
  intro ⟨u,size,eq⟩
  let w := box.filter (line u)
  have incl : w ⊆ u := by
    intro i hi
    simpa [line] using (List.mem_filter.mp hi).2
  have small := List.Nodup.length_le_of_subset (List.Pairwise.filter (line u) nd) incl
  change w.length ≤ u.length at small
  have good := List.all_eq_true.mp check w (filtered_choice box (line u))
  have obs : sample w N = sample s N := by
    apply List.map_congr_left
    intro t ht
    have bound := List.mem_range.mp ht
    have e : trace (line w) t = trace (line u) t := by
      apply cone
      intro i hlo hhi
      have inside := cover i (by omega) (by omega)
      simp [line,w,inside]
    exact e.trans (congrFun eq t)
  simp [obs] at good
  omega

def four : List Int := [-3,-2,-1,0]
def nextThree : List Int := [-4,-3,1]
private def boxFive : List Int := [-5,-4,-3,-2,-1,0,1,2,3,4,5]
private def boxFour : List Int := [-4,-3,-2,-1,0,1,2,3,4]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem four_lower : ¬Budget (trace (line four)) 3 := by
  apply cost_certificate four boxFive 5 3 (by decide)
  · intro i a b; simp [boxFive]; omega
  · decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem three_lower : ¬Budget (trace (line nextThree)) 2 := by
  apply cost_certificate nextThree boxFour 4 2 (by decide)
  · intro i a b; simp [boxFour]; omega
  · decide

private theorem budget_mono {b : Nat → Bool} {k m : Nat} (le : k≤m) :
    Budget b k → Budget b m := fun ⟨s,hs,eq⟩ => ⟨s,Nat.le_trans hs le,eq⟩

theorem four_steps_to_three : evol (line four) 1 = line nextThree := by
  funext i
  simp [evol,Rule30Jen.rule,line,four,nextThree]
  by_cases a : i = -4 <;> by_cases b : i = -3 <;> by_cases c : i = -2 <;>
    by_cases d : i = -1 <;> by_cases e : i = 0 <;> by_cases f : i = 1 <;>
    try (subst_vars; decide)
  have outside (z : Int) (hz : z=i-1 ∨ z=i+1) :
      z ≠ -3 ∧ z ≠ -2 ∧ z ≠ -1 ∧ z ≠ 0 := by omega
  obtain ⟨l₁,l₂,l₃,l₄⟩ := outside (i-1) (Or.inl rfl)
  obtain ⟨r₁,r₂,r₃,r₄⟩ := outside (i+1) (Or.inr rfl)
  simp [a,b,c,d,e,f,l₁,l₂,l₃,l₄,r₁,r₂,r₃,r₄]

theorem shift_trace (x : Int → Bool) : shift (trace x) = trace (evol x 1) := by
  funext t
  simpa [shift,trace,Nat.add_comm] using (restart x 1 t 0).symm

/-- Exact costs of two successive infinite histories: strict decrease. -/
theorem cost_decreases : IsCost (trace (line four)) 4 ∧ IsCost (shift (trace (line four))) 3 := by
  rw [shift_trace, four_steps_to_three]
  exact ⟨⟨⟨four,by decide,rfl⟩,fun _ small hyp => four_lower (budget_mono (by omega) hyp)⟩,
    ⟨⟨nextThree,by decide,rfl⟩,fun _ small hyp => three_lower (budget_mono (by omega) hyp)⟩⟩

/-- Evaluate the inverse from the proposed trace and the observed right half.
Equality everywhere with this reconstructed row is necessary and sufficient. -/
theorem inverse_test (x : Int → Bool) (b : Nat → Bool) :
    trace x = b ↔ x = conf x b := by
  constructor
  · intro h
    apply unique (fun p hp => ((realize x b).1 p hp).symm)
    intro t
    exact (congrFun h t).trans ((realize x b).2 t).symm
  · intro e
    funext t
    exact (congrArg (fun y => evol y t 0) e).trans ((realize x b).2 t)

open Rule30ControlledResponse

/-- Repeated terminal replacements add exactly one occupied cell per step. -/
def pumped (a : Bool) : Nat → List Bool
  | 0 => [a,true]
  | n+1 => a :: (!a) :: pumped a n

private theorem pump_once (a : Bool) :
    SameResponse (word (pumped a 1)) (word (pumped a 0)) := by
  cases a with
  | false => exact sameResponse_trans (tail_101_response [false]) (tail_011_response [])
  | true => exact sameResponse_trans (tail_011_response [true]) (tail_101_response [])

theorem pump_response (a : Bool) (n : Nat) :
    SameResponse (word (pumped a n)) (word [a,true]) := by
  induction n with
  | zero => exact sameResponse_refl _
  | succ n ih =>
    have pref := sameResponse_withPrefix ih [a,!a]
    rw [← word_append, ← word_append] at pref
    exact sameResponse_trans pref (pump_once a)

theorem pump_ones (a : Bool) (n : Nat) :
    (pumped a n).count true = n + (if a then 2 else 1) := by
  induction n with
  | zero => cases a <;> decide
  | succ n ih => cases a <;> simp_all [pumped,Nat.add_assoc]

theorem pump_length (a : Bool) (n : Nat) : (pumped a n).length = 2*n+2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pumped,ih]; omega

theorem pump_center (left : Int → Bool) (bs : List Bool) (a : Bool) (n : Nat) :
    trace (splice left (word (bs ++ pumped a n))) = trace (splice left (word (bs ++ [a,true]))) := by
  funext t
  apply splice_same_center
  rw [word_append,word_append]
  exact sameResponse_withPrefix (pump_response a n) bs

private def start (extra : Bool) (p : Int) := decide (p=0 ∨ (extra=true ∧ p=1))
private def commonLeft := line [-2,-1]

private theorem at_two (extra : Bool) : evol (start extra) 2 =
    splice commonLeft (word (if extra then [false,true,true] else [false,true])) := by
  funext p
  by_cases neg : p < -2
  · have hz (q : Int) (hq : q < 0) : start extra q=false := by
      simp [start,show q≠0 by omega,show q≠1 by omega]
    rw [evol_eq_false_of_lt hz 2 p (by omega)]
    simp [splice,show p≤0 by omega,commonLeft,line,show p≠ -2 by omega,show p≠ -1 by omega]
  by_cases pos : 3<p
  · have hr (q : Int) (hq : 1 < q) : start extra q=false := by
      simp [start,show q≠0 by omega,show q≠1 by omega]
    rw [evol_eq_false_of_gt hr 2 p (by omega)]
    have h : p.toNat-1=(p.toNat-4)+3 := by omega
    cases extra <;> simp [splice,show ¬p≤0 by omega,word,h,List.getD]
  have values : p= -2 ∨ p= -1 ∨ p=0 ∨ p=1 ∨ p=2 ∨ p=3 := by omega
  rcases values with h|h|h|h|h|h <;> subst p <;> cases extra <;> decide

theorem pair_matches_singleton : trace (start true) = Rule30Prize.center := by
  have compare : trace (start true) = trace (start false) := by
    funext t
    match t with
    | 0 => decide
    | 1 => decide
    | n+2 =>
      change evol (start true) (n+2) 0 = evol (start false) (n+2) 0
      rw [Nat.add_comm n 2,← restart,← restart (start false),at_two,at_two]
      exact tail_011_center commonLeft [] n
  rw [compare]
  have e : start false = seed := by funext p; simp [start,seed]
  funext t
  exact (congrArg (fun x => evol x t 0) e).trans (evol_seed t 0)

private theorem translate (x : Int → Bool) (q : Int) (t : Nat) (i : Int) :
    evol (fun p => x (p+q)) t i = evol x t (i+q) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    unfold evol
    rw [ih,ih,ih,show i-1+q=i+q-1 by omega,show i+1+q=i+q+1 by omega]

/-- Word at sites 0,1,..., extended by white in both directions. -/
def embedded (w : List Bool) (p : Int) :=
  splice (fun _ => false) (word w) (p+1)

private theorem embed_pair : embedded [true,true] = start true := by
  funext p
  by_cases neg : p<0
  · simp [embedded,splice,start,show p+1≤0 by omega,show p≠0 by omega,show p≠1 by omega]
  by_cases zero : p=0
  · subst p; decide
  by_cases one : p=1
  · subst p; decide
  have e : (p+1).toNat-1=(p.toNat-2)+2 := by omega
  simp [embedded,splice,start,zero,one,show ¬p+1≤0 by omega,e,word,List.getD]

/-- The exact original singleton trace has a finite realization of every
population n+2, in addition to its unique one-cell realization. -/
theorem singleton_unbounded_fiber (n : Nat) :
    trace (embedded (pumped true n)) = Rule30Prize.center ∧ (pumped true n).count true = n+2 := by
  refine ⟨?_,pump_ones true n⟩
  rw [← pair_matches_singleton,← embed_pair]
  let w := word (pumped true n)
  let v := word [true,true]
  let left := fun (_ : Int) => false
  have pr := feedback_left_equal (x:=splice left w) (y:=splice left v)
    (fun p hp => by simp [splice,hp]) (by rw [rightPart_splice,rightPart_splice]; exact pump_response true n)
  funext t
  unfold trace embedded
  rw [translate,translate]
  exact (sameResponse_observe (pr t).2).1

private theorem least_budget (b : Nat → Bool) (j : Nat) (h : Budget b j) :
    ∃ k, IsCost b k := by
  classical
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases below : ∃ k, k<j ∧ Budget b k
    · obtain ⟨k,hk,ok⟩ := below
      exact ih k hk ok
    · exact ⟨j,h,fun k hk ok => below ⟨k,hk,ok⟩⟩

noncomputable def K (b : Nat → Bool) (finite : ∃ k, Budget b k) : Nat :=
  Classical.choose (least_budget b finite.choose finite.choose_spec)

theorem K_spec (b : Nat → Bool) (finite : ∃ k, Budget b k) : IsCost b (K b finite) :=
  Classical.choose_spec (least_budget b finite.choose finite.choose_spec)

theorem cost_unique {b : Nat → Bool} {j k : Nat} (a : IsCost b j) (c : IsCost b k) : j=k := by
  rcases Nat.lt_trichotomy j k with h|e|h
  · exact (c.2 _ h a.1).elim
  · exact e
  · exact (a.2 _ h c.1).elim

/-- One actual iterate of a minimum seed is a competitor for the shifted trace. -/
theorem shift_budget {b : Nat → Bool} {k : Nat} (h : Budget b k) : Budget (shift b) (3*k) := by
  obtain ⟨s,hs,rfl⟩ := h
  let ns := s ++ s.map (fun i => i+1) ++ s.map (fun i => i-1)
  let u := ns.filter (evol (line s) 1)
  have size : u.length ≤ 3*k := by
    have hl := List.length_filter_le (evol (line s) 1) ns
    simp [u,ns] at *; omega
  refine ⟨u,size,?_⟩
  rw [shift_trace]
  apply congrArg trace
  funext p
  by_cases inside : p ∈ ns
  · simp [line,u,inside]
  have clear (q : Int) (hq : q=p-1 ∨ q=p ∨ q=p+1) : line s q = false := by
    cases eq : line s q with
    | false => rfl
    | true =>
      have mem : q∈s := by simpa [line] using eq
      apply False.elim ∘ inside
      rcases hq with h|h|h
      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨q,mem,by omega⟩))
      · exact List.mem_append_left _ (List.mem_append_left _ (h ▸ mem))
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨q,mem,by omega⟩)
  have no : evol (line s) 1 p = false := by
    change Rule30Jen.rule (line s (p-1)) (line s p) (line s (p+1)) = false
    rw [clear _ (Or.inl rfl),clear _ (Or.inr (Or.inl rfl)),clear _ (Or.inr (Or.inr rfl))]
    rfl
  simp [line,u,inside,no]

theorem shift_cost_bound (b : Nat → Bool) (h : ∃ k, Budget b k) :
    ∃ hs, K (shift b) hs ≤ 3*K b h := by
  have shifted := shift_budget (K_spec b h).1
  let hs : ∃ k, Budget (shift b) k := ⟨_,shifted⟩
  refine ⟨hs,?_⟩
  have no := (K_spec _ hs).2 (3*K b h)
  by_cases le : K (shift b) hs ≤ 3*K b h
  · exact le
  · exact (no (by omega) shifted).elim

private def ageOne : List Int := [-1,0,1]

private theorem seed_next : evol (line [0]) 1 = line ageOne := by
  funext i
  by_cases a : i= -1 <;> by_cases b : i=0 <;> by_cases c : i=1 <;> try (subst_vars; decide)
  simp [evol,line,Rule30Jen.rule,ageOne,a,b,c,show i-1≠0 by omega,show i+1≠0 by omega]

theorem sharp_shift_factor : IsCost Rule30Prize.center 1 ∧ IsCost (shift Rule30Prize.center) 3 := by
  have id : trace (line [0]) = Rule30Prize.center := by
    have h : line [0] = seed := by funext i; simp [line,seed]
    funext t; exact (congrArg (fun x => evol x t 0) h).trans (evol_seed t 0)
  rw [← id,shift_trace,seed_next]
  have one : ¬Budget (trace (line [0])) 0 := by
    apply cost_certificate [0] [0] 0 0 (by decide)
    · intro i a b; simp; omega
    · decide
  have three : ¬Budget (trace (line ageOne)) 2 := by
    apply cost_certificate ageOne [-2,-1,0,1,2] 2 2 (by decide)
    · intro i a b; simp; omega
    · decide
  exact ⟨⟨⟨[0],by decide,rfl⟩,fun _ hj h => one (budget_mono (by omega) h)⟩,
    ⟨⟨ageOne,by decide,rfl⟩,fun _ hj h => three (budget_mono (by omega) h)⟩⟩

/-- The shift on realized histories is not injective. These two translated
age-one rows are {-2,-1,0} and {-2,-1,1}. -/
def forkRow (extra : Bool) (p : Int) := evol (start extra) 1 (p+1)

theorem shift_merges_histories :
    trace (forkRow true) ≠ trace (forkRow false) ∧
    shift (trace (forkRow true)) = shift (trace (forkRow false)) := by
  constructor
  · intro h
    exact (by decide : trace (forkRow true) 0 ≠ trace (forkRow false) 0) (congrFun h 0)
  · funext t
    unfold shift trace forkRow
    rw [translate,translate,restart,restart,show 1+(t+1)=2+t by omega,
      ← restart,← restart (start false),at_two,at_two]
    let left := commonLeft
    have e := feedback_left_equal (x:=splice left (word [false,true,true]))
      (y:=splice left (word [false,true]))
      (fun p hp => by simp [splice,hp])
      (by rw [rightPart_splice,rightPart_splice]; exact tail_011_response []) t
    exact (sameResponse_observe e.2).1

/-- Grow both sides of the light cone; retain exactly the branches passing
the next observation and the fixed population budget. -/
private def shell (n : Nat) : List Int := [-(n:Int),n]
private def sites : Nat → List Int
  | 0 => [0]
  | n+1 => shell (n+1) ++ sites n

private theorem sites_mem (n : Nat) (i : Int) :
    i ∈ sites n ↔ -(n:Int)≤i ∧ i≤n := by
  induction n with
  | zero => simp [sites]; omega
  | succ n ih => simp [sites,shell,ih]; omega

private theorem sites_nd (n : Nat) : (sites n).Nodup := by
  induction n with
  | zero => decide
  | succ n ih => simp [sites,shell,sites_mem,ih]; omega

private def keep (b : Nat → Bool) (k n : Nat) (w : List Int) :=
  decide (w.length≤k) && (trace (line w) n == b n)

private def survivors (b : Nat → Bool) (k : Nat) : Nat → List (List Int)
  | 0 => (choices [0]).filter (keep b k 0)
  | n+1 => ((survivors b k n).flatMap (fun w =>
      (choices (shell (n+1))).map (fun e => e ++ w))).filter (keep b k (n+1))

private theorem survivor_row (u : List Int) {k : Nat} (size : u.length≤k) (n : Nat) :
    (sites n).filter (line u) ∈ survivors (trace (line u)) k n := by
  let x := line u
  let w := fun t => (sites t).filter x
  change w n ∈ survivors (trace x) k n
  have passes (t : Nat) : keep (trace x) k t (w t)=true := by
    have incl : w t ⊆ u := fun _ hi => by simpa [x,line] using (List.mem_filter.mp hi).2
    have sz := List.Nodup.length_le_of_subset (List.Pairwise.filter x (sites_nd t)) incl
    have obs : trace (line (w t)) t=trace x t := by
      apply cone
      intro i lo hi
      have mem := (sites_mem t i).mpr (by omega)
      change ((sites t).filter x).contains i = x i
      simp [mem]
    simp [keep,obs,show (w t).length≤k from Nat.le_trans sz size]
  induction n with
  | zero => exact List.mem_filter.mpr ⟨filtered_choice [0] x,passes 0⟩
  | succ n ih =>
    apply List.mem_filter.mpr
    refine ⟨List.mem_flatMap.mpr ⟨w n,ih,List.mem_map.mpr ⟨_,filtered_choice _ x,?_⟩⟩,passes _⟩
    simp [w,sites]

private theorem survivor_sound {b : Nat → Bool} {k : Nat} (h : Budget b k) (n : Nat) :
    ∃ w, w ∈ survivors b k n := by
  obtain ⟨u,size,rfl⟩ := h
  exact ⟨_,survivor_row u size n⟩

def fromAge (a : Nat) (t : Nat) := Rule30Prize.center (a+t)
def ageThree : List Int := [-3,-2,0,1,2,3]
def ageFour : List Int := [-4,-3,0,4]

private theorem age_trace (a : Nat) (s : List Int)
    (bounded : ∀ i ∈ s, -(a:Int)≤i ∧ i≤a)
    (localEq : (sites a).all (fun i => line s i == Rule30Jen.cell a i) = true) :
    trace (line s) = fromAge a := by
  have roweq : line s = evol seed a := by
    funext i
    by_cases mem : i∈sites a
    · rw [evol_seed]; exact beq_iff_eq.mp (List.all_eq_true.mp localEq i mem)
    have no : i∉s := fun he => mem ((sites_mem a i).mpr (bounded i he))
    have right (p : Int) (hp : 0<p) : seed p=false := by simp [seed,show p≠0 by omega]
    have left (p : Int) (hp : p<0) : seed p=false := by simp [seed,show p≠0 by omega]
    have out : ¬ (-(a:Int)≤i ∧ i≤a) := fun h => mem ((sites_mem a i).mpr h)
    by_cases lo : i < -(a:Int)
    · rw [evol_eq_false_of_lt left a i (by omega)]; simp [line,no]
    · rw [evol_eq_false_of_gt right a i (by omega)]; simp [line,no]
  funext t
  rw [trace,roweq,restart,evol_seed]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem age_three_closed : survivors (trace (line ageThree)) 5 9 = [] := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem age_four_closed : survivors (trace (line ageFour)) 3 7 = [] := by decide

/-- Strict decrease along the official singleton trajectory itself. -/
theorem singleton_cost_drop : IsCost (fromAge 3) 6 ∧ IsCost (fromAge 4) 4 := by
  have id3 := age_trace 3 ageThree (by intro i hi; simp [ageThree] at hi; omega) (by decide)
  have id4 := age_trace 4 ageFour (by intro i hi; simp [ageFour] at hi; omega) (by decide)
  rw [← id3,← id4]
  constructor
  · refine ⟨⟨ageThree,by decide,rfl⟩,fun j small h => ?_⟩
    obtain ⟨_,bad⟩ := survivor_sound (k:=5) (budget_mono (by omega) h) 9
    rw [age_three_closed] at bad
    exact List.not_mem_nil bad
  · refine ⟨⟨ageFour,by decide,rfl⟩,fun j small h => ?_⟩
    obtain ⟨_,bad⟩ := survivor_sound (k:=3) (budget_mono (by omega) h) 7
    rw [age_four_closed] at bad
    exact List.not_mem_nil bad

/-- A putative period forces the same entire center trace on each sampled
row, while rows of any prescribed small population have density zero. -/
theorem periodic_phase_fiber (T P : Nat) (hp : 0<P)
    (period : ∀ t, T≤t → Rule30Prize.center (t+P)=Rule30Prize.center t) (phase : Nat) :
    (∀ i, trace (evol seed (T+phase+i*P)) = fromAge (T+phase)) ∧
    (∀ k m, 0<m → ∃ B, ∀ n, B≤n → ∀ a,
      hits (fun i => ¬Many (fun j => Rd seed 0 j (T+phase+i*P)) (k+1) 0) a n*m≤n) := by
  constructor
  · intro i
    funext t
    rw [trace,restart,evol_seed]
    have eq := Rule30Jen.periodic_mul period i (T+phase+t) (by omega)
    simpa only [fromAge,Rule30Prize.center,show T+phase+t+i*P=T+phase+i*P+t by omega] using eq
  · intro k m hm
    exact population_density_zero (lo:=0) (hi:=0) (x:=seed) (by decide)
      (fun p hp => by simp [seed,show p≠0 by omega])
      (fun p hp => by simp [seed,show p≠0 by omega])
      (T+phase) P hp k 0 m hm

private theorem saturates {s u : List Int} (nd : s.Nodup) (le : u.length≤s.length)
    (sub : s ⊆ u) : line u = line s := by
  funext i
  by_cases hi : i∈s
  · simp [line,hi,sub hi]
  by_cases extra : i∈u
  · have distinct : (i::s).Nodup := List.nodup_cons.mpr ⟨hi,nd⟩
    have subset : i::s ⊆ u := List.cons_subset.mpr ⟨extra,sub⟩
    have count := distinct.length_le_of_subset subset
    simp at count; omega
  · simp [line,hi,extra]

private def containsSites (w s : List Int) := s.all (fun i => w.contains i)

private theorem complete_pair {s v u : List Int} {n : Nat}
    (ns : s.Nodup) (nv : v.Nodup) (len : s.length=v.length) (size : u.length≤s.length)
    (obs : trace (line u)=trace (line s))
    (cert : (survivors (trace (line s)) s.length n).all
      (fun w => containsSites w s || containsSites w v) = true) :
    line u=line s ∨ line u=line v := by
  have ok := survivor_row u size n
  rw [obs] at ok
  have hit := List.all_eq_true.mp cert _ ok
  have extend (z : List Int) (h : containsSites ((sites n).filter (line u)) z=true) : z⊆u := by
    intro i hi
    have m := List.all_eq_true.mp h i hi
    have mem : i∈(sites n).filter (line u) := by simpa using m
    simpa [line] using (List.mem_filter.mp mem).2
  rcases Bool.or_eq_true_iff.mp hit with a|b
  · exact Or.inl (saturates ns size (extend _ a))
  · exact Or.inr (saturates nv (len ▸ size) (extend _ b))

def ageTwo : List Int := [-2,-1,2]
def ageThreeTwin : List Int := [-3,-2,0,1,2,4]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem pair_cert3 :
    (survivors (trace (line ageThree)) 6 12).all
      (fun w => containsSites w ageThree || containsSites w ageThreeTwin) = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem single_cert4 :
    (survivors (trace (line ageFour)) 4 8).all
      (fun w => containsSites w ageFour || containsSites w ageFour) = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem single_cert2 :
    (survivors (trace (line ageTwo)) 3 8).all
      (fun w => containsSites w ageTwo || containsSites w ageTwo) = true := by decide

private theorem age_three_twin_trace : trace (line ageThreeTwin) = trace (line ageThree) := by
  have split (b : Bool) : line (if b then ageThreeTwin else ageThree) =
      splice (line [-3,-2,0]) (word (if b then [true,true,false,true] else [true,true,true])) := by
    funext p
    by_cases l : p≤0
    · cases b <;> simp [line,ageThreeTwin,ageThree,splice,l,
        show p≠1 by omega,show p≠2 by omega,show p≠3 by omega,show p≠4 by omega]
    by_cases r : p>4
    · have q : p.toNat-1=(p.toNat-5)+4 := by omega
      cases b <;> simp [line,ageThreeTwin,ageThree,splice,l,word,q,List.getD,
        show p≠ -3 by omega,show p≠ -2 by omega,show p≠0 by omega,
        show p≠1 by omega,show p≠2 by omega,show p≠3 by omega,show p≠4 by omega]
    have choices : p=1 ∨ p=2 ∨ p=3 ∨ p=4 := by omega
    rcases choices with eq|eq|eq|eq <;> subst p <;> cases b <;> decide
  funext t
  exact (congrArg (fun x => evol x t 0) (split true)).trans
    ((tail_101_center (line [-3,-2,0]) [true] t).trans
      (congrArg (fun x => evol x t 0) (split false)).symm)

theorem exact_minimizers_three (u : List Int) (small : u.length≤6) :
    trace (line u)=fromAge 3 ↔ line u=line ageThree ∨ line u=line ageThreeTwin := by
  rw [← age_trace 3 ageThree (by intro i hi; simp [ageThree] at hi; omega) (by decide)]
  constructor
  · intro h; exact complete_pair (by decide) (by decide) (by decide) small h pair_cert3
  · rintro (eq|eq)
    · rw [eq]
    · rw [eq]; exact age_three_twin_trace

theorem exact_minimizer_four (u : List Int) (small : u.length≤4) :
    trace (line u)=fromAge 4 ↔ line u=line ageFour := by
  rw [← age_trace 4 ageFour (by intro i hi; simp [ageFour] at hi; omega) (by decide)]
  constructor
  · intro h
    rcases complete_pair (by decide) (by decide) rfl small h single_cert4 with a|a <;> exact a
  · intro h; rw [h]

theorem exact_minimizer_two (u : List Int) (small : u.length≤3) :
    trace (line u)=fromAge 2 ↔ line u=line ageTwo := by
  rw [← age_trace 2 ageTwo (by intro i hi; simp [ageTwo] at hi; omega) (by decide)]
  constructor
  · intro h
    rcases complete_pair (by decide) (by decide) rfl small h single_cert2 with a|a <;> exact a
  · intro h; rw [h]

private theorem sites_length (t : Nat) : (sites t).length = 2*t+1 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [sites,shell,ih]; omega

private theorem actual_budget (t : Nat) : Budget (fromAge t) (2*t+1) := by
  let s := (sites t).filter (Rule30Jen.cell t)
  have size : s.length ≤ 2*t+1 := by rw [← sites_length]; exact List.length_filter_le _ _
  refine ⟨s,size,age_trace t s ?_ ?_⟩
  · intro i hi; exact (sites_mem t i).mp (List.mem_filter.mp hi).1
  · apply List.all_eq_true.mpr
    intro i hi
    simp [line,s,hi]

/-- Intrinsic minimum for the temporal tail at age t of the official seed. -/
noncomputable def singletonCost (t : Nat) : Nat := K (fromAge t) ⟨_,actual_budget t⟩

theorem singleton_cost_spec (t : Nat) : IsCost (fromAge t) (singletonCost t) :=
  K_spec _ _

private theorem singleton_cost_le {t k : Nat} (h : Budget (fromAge t) k) : singletonCost t≤k := by
  by_cases le : singletonCost t≤k
  · exact le
  · exact ((singleton_cost_spec t).2 k (by omega) h).elim

/-- Explicitly choose a representative before T+P for every temporal tail. -/
theorem periodic_cost_classes (T P : Nat) (hp : 0<P)
    (h : ∀ t, T≤t → Rule30Prize.center (t+P)=Rule30Prize.center t) (a : Nat) :
    ∃ j, j<T+P ∧ fromAge a=fromAge j ∧ singletonCost a=singletonCost j := by
  by_cases early : a<T
  · exact ⟨a,by omega,rfl,rfl⟩
  let r := (a-T)%P
  let q := (a-T)/P
  have hr : r<P := Nat.mod_lt _ hp
  have split : T+r+q*P=a := by
    have e := Nat.mod_add_div (a-T) P
    rw [Nat.mul_comm P] at e
    dsimp [r,q]; omega
  have eq : fromAge a=fromAge (T+r) := by
    funext t
    have e := Rule30Jen.periodic_mul h q (T+r+t) (by omega)
    simpa [fromAge,show T+r+t+q*P=a+t by omega] using e
  have left := singleton_cost_spec a
  rw [eq] at left
  exact ⟨T+r,by omega,eq,cost_unique left (singleton_cost_spec _)⟩

/-- An unconditional sufficient criterion for exactly the official target.
The unboundedness assumption itself is the outstanding arithmetic question. -/
theorem problem1_of_unbounded_minimum (unbounded : ∀ k, ∃ a, k<singletonCost a) :
    Rule30Prize.Problem1 := by
  intro ⟨T,P,hp,per⟩
  obtain ⟨a,large⟩ := unbounded (2*(T+P)-1)
  obtain ⟨j,small,_,eq⟩ := periodic_cost_classes T P hp per a
  have bound := singleton_cost_le (actual_budget j)
  omega

open Ruliology.CellularAutomata Rule30Realization Rule30CenterRuns

/-- A solid black temporal prefix forces, and is forced by, a left
checkerboard. The right initial half is completely free. -/
theorem black_prefix_iff (x : Int → Bool) (L : Nat) :
    (∀ t, t<L → trace x t=true) ↔ (∀ j, j<L → x (-(j:Int))=ev j) := by
  constructor
  · intro h j hj
    have e := black_triangle_evol x 0 0 L (by simpa [trace] using h) j 0 (by omega) (by omega)
    simpa [evol] using e
  · intro start
    have layer (t : Nat) : ∀ j, t+j<L → evol x t (-(j:Int))=ev j := by
      induction t with
      | zero => exact fun j hj => start j (by omega)
      | succ t ih =>
        intro j hj
        change Rule30Jen.rule (evol x t (-↑j-1)) (evol x t (-↑j)) (evol x t (-↑j+1))=ev j
        rw [show -(j:Int)-1= -((j+1:Nat):Int) by omega,ih (j+1) (by omega),ih j (by omega),ev_succ]
        cases j with
        | zero => rfl
        | succ j =>
          rw [show -((j+1:Nat):Int)+1= -(j:Int) by omega,ih j (by omega),ev_succ]
          cases ev j <;> rfl
    intro t ht
    exact layer t 0 (by omega)

private def leftStripe : Nat → List Int
  | 0 => []
  | m+1 => -(2*(m:Int)) :: leftStripe m

private theorem stripe_mem (m : Nat) (p : Int) :
    p∈leftStripe m ↔ ∃ j : Nat, j<m ∧ p= -(2*(j:Int)) := by
  induction m with
  | zero => simp [leftStripe]
  | succ m ih =>
    rw [leftStripe,List.mem_cons,ih]
    constructor
    · rintro (h|⟨j,h,e⟩)
      · exact ⟨m,by omega,h⟩
      · exact ⟨j,by omega,e⟩
    · rintro ⟨j,h,e⟩
      by_cases eq : j=m
      · exact Or.inl (eq ▸ e)
      · exact Or.inr ⟨j,by omega,e⟩

private theorem stripe_count (m : Nat) : (leftStripe m).Nodup ∧ (leftStripe m).length=m := by
  induction m with
  | zero => exact ⟨List.nodup_nil,rfl⟩
  | succ m ih =>
    refine ⟨List.nodup_cons.mpr ⟨?_,ih.1⟩,by simp [leftStripe,ih.2]⟩
    intro h
    obtain ⟨_,_,_⟩ := (stripe_mem _ _).mp h
    omega

/-- Exact minimum population for L consecutive black readings. -/
theorem sharp_black_prefix (L k : Nat) :
    (∃ s : List Int, s.length≤k ∧ ∀ t, t<L → trace (line s) t=true) ↔ (L+1)/2≤k := by
  let m := (L+1)/2
  constructor
  · rintro ⟨s,cap,run⟩
    have forced := (black_prefix_iff (line s) L).mp run
    have incl : leftStripe m ⊆ s := by
      intro p mem
      obtain ⟨j,hj,rfl⟩ := (stripe_mem _ _).mp mem
      have e := forced (2*j) (by dsimp [m] at hj; omega)
      simpa [line,ev] using e
    have size := List.Nodup.length_le_of_subset (stripe_count m).1 incl
    rw [(stripe_count m).2] at size
    exact Nat.le_trans size cap
  · intro bound
    refine ⟨leftStripe m,by simpa [(stripe_count m).2] using bound,(black_prefix_iff _ L).mpr ?_⟩
    intro j hj
    by_cases even : j%2=0
    · have mem := (stripe_mem m (-(j:Int))).mpr ⟨j/2,by dsimp [m]; omega,by omega⟩
      simp [line,ev,even,mem]
    · have no : -(j:Int)∉leftStripe m := by
        intro mem
        obtain ⟨_,_,e⟩ := (stripe_mem _ _).mp mem
        omega
      simp [line,ev,even,no]

theorem singleton_black_run_cost (a L : Nat) (h : ∀ t, t<L → Rule30Prize.center (a+t)=true) :
    (L+1)/2≤singletonCost a := by
  obtain ⟨s,size,eq⟩ := (singleton_cost_spec a).1
  exact (sharp_black_prefix L _).mp ⟨s,size,fun t ht => (congrFun eq t).trans (h t ht)⟩


open Ruliology.CellularAutomata Rule30Realization

/-- Number of binary words of length n with at most k ones. -/
private def lanes : Nat → Nat → Nat
  | 0,_ => 1
  | _+1,0 => 1
  | n+1,k+1 => lanes n (k+1) + lanes n k

/-- The j-th coordinate of all such words, transposed into a bit plane.
The lower lanes have top spatial bit zero; the upper lanes have it one. -/
private def axis : Nat → Nat → Nat → Nat
  | 0,_,_ => 0
  | _+1,0,_ => 0
  | n+1,k+1,j =>
    if j=n then (2^(lanes n k)-1) <<< lanes n (k+1)
    else axis n (k+1) j ||| (axis n k j <<< lanes n (k+1))

private theorem axis_bound (n k j : Nat) : axis n k j < 2^(lanes n k) := by
  induction n generalizing k with
  | zero => simp [axis,lanes]
  | succ n ih =>
    cases k with
    | zero => simp [axis,lanes]
    | succ k =>
      apply Nat.lt_pow_two_of_testBit
      intro u hu
      change lanes n (k+1)+lanes n k ≤ u at hu
      have upper : u-lanes n (k+1) ≥ lanes n k := by omega
      have lower : u≥lanes n (k+1) := by omega
      simp only [axis]
      split
      · simp [Nat.testBit_shiftLeft,show ¬u-lanes n (k+1)<lanes n k by omega]
      · simp [Nat.testBit_shiftLeft,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (ih (k+1))
            (Nat.pow_le_pow_right (by decide) lower)),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (ih k) (Nat.pow_le_pow_right (by decide) upper))]

private def space (i : Int) : Nat → List Int
  | 0 => []
  | n+1 => (i+n)::space i n

private theorem space_lt {i j : Int} {n : Nat} (h : j ∈ space i n) : j<i+n := by
  induction n with
  | zero => simp [space] at h
  | succ n ih => rcases List.mem_cons.mp h with eq|h <;> first | omega | (have := ih h; omega)

private theorem space_nd (i : Int) (n : Nat) : (space i n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih => exact List.nodup_cons.mpr ⟨fun h => (Int.lt_irrefl _) (space_lt h),ih⟩

private theorem some_lane (x : Int → Bool) (i : Int) (n k : Nat)
    (cap : ((space i n).filter x).length≤k) :
    ∃ q, q<lanes n k ∧ ∀ j, j<n → (axis n k j).testBit q=x (i+j) := by
  induction n generalizing k with
  | zero => exact ⟨0,by simp [lanes],by omega⟩
  | succ n ih =>
    cases b : x (i+n) with
    | false =>
      simp [space,b] at cap
      obtain ⟨q,hq,h⟩ := ih k cap
      cases k with
      | zero =>
        refine ⟨0,by simp [lanes],fun j hj => ?_⟩
        by_cases eq : j=n
        · simp [axis,eq,b]
        · have prev := h j (by omega)
          cases n <;> simpa [axis] using prev
      | succ k =>
        refine ⟨q,by simp only [lanes]; omega,fun j hj => ?_⟩
        by_cases eq : j=n
        · simp [axis,eq,b,Nat.testBit_shiftLeft,show ¬q≥lanes n (k+1) by omega]
        · simp [axis,eq,Nat.testBit_shiftLeft,show ¬q≥lanes n (k+1) by omega,h j (by omega)]
    | true =>
      simp [space,b] at cap
      cases k with
      | zero => omega
      | succ k =>
        obtain ⟨q,hq,h⟩ := ih k (by omega)
        let a := lanes n (k+1)
        refine ⟨a+q,by simp [lanes,a]; omega,fun j hj => ?_⟩
        have sub : a+q-lanes n (k+1)=q := by dsimp [a]; omega
        have le : lanes n (k+1)≤a+q := by dsimp [a]; omega
        by_cases eq : j=n
        · simp [axis,eq,b,Nat.testBit_shiftLeft,sub,le,Nat.testBit_two_pow_sub_one,hq]
        · have lo : (axis n (k+1) j).testBit (a+q)=false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (axis_bound n (k+1) j) (Nat.pow_le_pow_right (by decide) le))
          simp [axis,eq,Nat.testBit_shiftLeft,sub,le,lo,h j (by omega)]

def readingBlock (b : Nat → Bool) : Nat → List Bool
  | 0 => []
  | n+1 => b 0 :: readingBlock (shift b) n

/-- Pack the spatial coordinate as a block index and the candidate as a bit
inside that block. One integer update advances every candidate simultaneously. -/
private def board (plane : Nat → Nat) (stride : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (board plane stride n <<< stride) ||| plane n

/-- In this packing the last added coordinate is the low block. -/
private theorem board_bit (plane : Nat → Nat) (s n j q : Nat) (hj : j<n) (hq : q<s)
    (cap : ∀ i, plane i < 2^s) :
    (board plane s n).testBit ((n-1-j)*s+q) = (plane j).testBit q := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases eq : j=n
    · subst j; simp [board,Nat.testBit_shiftLeft,show ¬q≥s by omega]
    · have lt : j<n := by omega
      have off : (n+1-1-j)*s+q=s+((n-1-j)*s+q) := by
        rw [show n+1-1-j=(n-1-j)+1 by omega,Nat.succ_mul]; omega
      have clear : (plane n).testBit (s+((n-1-j)*s+q))=false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (cap n) (Nat.pow_le_pow_right (by decide) (by omega)))
      simp only [board,off,Nat.testBit_or,Nat.testBit_shiftLeft,clear,Bool.or_false]
      simp [ih lt]

private def initial (r k : Nat) :=
  let n := 2*r+1
  board (fun j => axis n k (n-1-j)) (lanes n k) n

private def sweep (s w : Nat) := w ^^^ ((w >>> s) ||| (w >>> (s+s)))

private def boardTrace (s : Nat) : Nat → Nat → List Nat
  | 0,w => [w &&& (2^s-1)]
  | r+1,w => ((w >>> ((r+1)*s)) &&& (2^s-1)) :: boardTrace s r (sweep s w)

private theorem board_sound (x : Int → Bool) (r s q : Nat) (i : Int) (w : Nat) (hq : q<s)
    (agree : ∀ j, j<2*r+1 → w.testBit (j*s+q)=x (i+j)) :
    (boardTrace s r w).map (·.testBit q) = readingBlock (fun t => evol x t (i+r)) (r+1) := by
  induction r generalizing x i w with
  | zero => simpa [boardTrace,readingBlock,evol,hq] using (congrArg (fun b => [b]) (agree 0 (by omega)))
  | succ r ih =>
    rw [boardTrace,List.map_cons,readingBlock]
    apply List.cons_eq_cons.mpr
    constructor
    · simp [evol,Nat.testBit_shiftRight,hq,agree (r+1) (by omega)]
    · rw [ih (evol x 1) (i+1) _ (by
        intro j hj
        simp only [sweep,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,evol,Rule30Jen.rule]
        rw [show s+(j*s+q)=(j+1)*s+q by rw [Nat.succ_mul]; omega,
          show s+s+(j*s+q)=(j+2)*s+q by rw [Nat.add_mul]; omega,
          agree j (by omega),agree (j+1) (by omega),agree (j+2) (by omega),
          show i+1+(j:Int)-1=i+j by omega,show i+((j+1:Nat):Int)=i+1+j by omega,
          show i+((j+2:Nat):Int)=i+1+j+1 by omega])]
      apply congrArg (fun f => readingBlock f (r+1)); funext t
      change evol (evol x 1) t (i+1+r)=evol x (t+1) (i+(r+1:Nat))
      rw [Rule30ZeroBoundaryBarriers.evol_restart,Nat.add_comm 1 t,show i+1+(r:Int)=i+((r+1:Nat):Int) by omega]

/-- Partition candidate lanes by each successive center bit. -/
private def visit (accept : Nat → Bool) : List Nat → Nat → Nat → Bool
  | [],pool,w => pool==0 || accept w
  | p::ps,pool,w => pool==0 ||
    (visit accept ps (pool ^^^ (pool &&& p)) (2*w) && visit accept ps (pool &&& p) (2*w+1))

private def pushBit (a : Nat) (b : Bool) := 2*a+(if b then 1 else 0)
private def label (bits : List Bool) := bits.foldl pushBit 0

private theorem visit_sound (accept : Nat → Bool) (ps : List Nat) (pool w q : Nat)
    (h : visit accept ps pool w=true) (inside : pool.testBit q=true) :
    accept ((ps.map (·.testBit q)).foldl pushBit w)=true := by
  have nonzero : pool≠0 := by intro e; simp [e] at inside
  induction ps generalizing pool w with
  | nil => simpa [visit,nonzero] using h
  | cons p ps ih =>
    simp [visit,nonzero] at h
    cases bit : p.testBit q with
    | false =>
      have member : (pool ^^^ (pool &&& p)).testBit q=true := by simp [inside,bit]
      simpa [bit,pushBit] using ih _ (2*w) h.1 member (fun e => by simp [e] at member)
    | true =>
      have member : (pool &&& p).testBit q=true := by simp [inside,bit]
      exact (by simpa [bit,pushBit] using ih _ (2*w+1) h.2 member (fun e => by simp [e] at member))

private theorem seg_snoc (b : Nat → Bool) (n : Nat) : readingBlock b (n+1)=readingBlock b n ++ [b n] := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => exact congrArg (b 0 :: ·) (ih (shift b))

private theorem from_acc (bs : List Bool) (a : Nat) :
    bs.foldl pushBit a = a*2^bs.length + label bs := by
  induction bs generalizing a with
  | nil => simp [label]
  | cons b bs ih =>
    change bs.foldl pushBit (pushBit a b) = a*2^(bs.length+1)+bs.foldl pushBit (pushBit 0 b)
    rw [ih (pushBit a b),ih (pushBit 0 b),Nat.pow_succ]
    simp only [pushBit,Nat.mul_zero,Nat.zero_add,Nat.add_mul]
    rw [Nat.mul_assoc,Nat.mul_comm 2,Nat.mul_assoc]
    omega

private theorem seg_len (b : Nat → Bool) (n : Nat) : (readingBlock b n).length=n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => simp [readingBlock,ih]

private theorem label_bound (b : Nat → Bool) (n : Nat) : label (readingBlock b n)<2^n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [seg_snoc,Nat.pow_succ]; simp only [label,List.foldl_append,List.foldl_cons,List.foldl_nil,pushBit]
    change 2*label (readingBlock b n)+(if b n then 1 else 0)<2^n*2
    split <;> omega

private def allowed (r : Nat) (rank : Nat → Nat) (v : Nat) :=
  decide ((if 2^r≤v then 1 else 0) + rank (v%2^r) ≤ rank (v/2))

private theorem edge_step (b : Nat → Bool) (r : Nat) (rank : Nat → Nat)
    (ok : allowed r rank (label (readingBlock b (r+1)))=true) :
    (if b 0 then 1 else 0)+rank (label (readingBlock (shift b) r)) ≤ rank (label (readingBlock b r)) := by
  have last : label (readingBlock b (r+1))/2 = label (readingBlock b r) := by
    rw [seg_snoc]; unfold label
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,pushBit]
    split <;> omega
  have first : label (readingBlock b (r+1)) = (if b 0 then 1 else 0)*2^r+label (readingBlock (shift b) r) := by
    change (readingBlock (shift b) r).foldl pushBit (pushBit 0 (b 0)) = _
    rw [from_acc,seg_len]; simp [pushBit]
  have bound := label_bound (shift b) r
  have pos := Nat.two_pow_pos r
  simp only [allowed,decide_eq_true_eq,last] at ok
  rw [first] at ok
  cases h : b 0 <;> simp_all [Nat.add_mod_left,Nat.mod_eq_of_lt,show ¬2^r≤label (readingBlock (shift b) r) by omega]

private def rankCertificate (r k : Nat) (rank : Nat → Nat) :=
  visit (allowed r rank) (boardTrace (lanes (2*r+1) k) r (initial r k)) (2^(lanes (2*r+1) k)-1) 0

private theorem rank_step (b : Nat → Bool) (r k : Nat) (rank : Nat → Nat)
    (cert : rankCertificate r k rank=true) (cheap : Budget b k) :
    (if b 0 then 1 else 0) + rank (label (readingBlock (shift b) r)) ≤ rank (label (readingBlock b r)) := by
  obtain ⟨s,hs,rfl⟩ := cheap
  let box := space (-(r:Int)) (2*r+1)
  have sub : box.filter (line s) ⊆ s := fun _ hi => by simpa [line] using (List.mem_filter.mp hi).2
  have size := List.Nodup.length_le_of_subset (List.Pairwise.filter (line s) (space_nd _ _)) sub
  obtain ⟨q,hq,agree⟩ := some_lane (line s) _ _ _ (Nat.le_trans size hs)
  let n := 2*r+1
  let d := lanes n k
  have init (j : Nat) (hj : j<n) : (initial r k).testBit (j*d+q) = line s (-(r:Int)+j) := by
    let p := n-1-j
    have rev : n-1-p=j := by dsimp [p]; omega
    have e := board_bit (fun z => axis n k (n-1-z)) d n p q (by dsimp [p]; omega) hq
      (fun z => axis_bound n k _)
    rw [rev] at e
    exact e.trans (agree j hj)
  have eq := board_sound (line s) r d q (-(r:Int)) (initial r k) hq init
  have good := visit_sound _ _ _ 0 q cert (by simpa using hq)
  rw [eq,show -(r:Int)+(r:Int)=0 by omega] at good
  exact edge_step _ r rank good

private def packedRanks : Nat → Nat
  | 0 => 0x20000000000000000000001804000000000000000000000000000000000000000000000001801000000804005125901856200000000100800006104321100144824920920844a2592d948c4930814002402490000002094890000030000000000000000000000010000020000000120000000000010080000410010000000000000000000000000080000000000000400000000000182410000582410400000010402000000000000000000000000000410410100020000200000000000080000000000c800000000000000000000000308004828b0ec00004100c2ca0512492522db5134502090002510030000000000010020000800000410090400000000000010000002000000c900b2480010080000000000002490820040000010000190000000000034094dd00911a28929b8d22402830000010804002412000000000080190090410000002521000400c00000d17418d14e22130014102480000430490002a021801aa6270b0522402c90142c3b232886446ec45c754b2d
  | 1 => 0x20000000000000008000000000000000000000000000060000900000000000000000000000000000000000000000000000000000000000904000000008000000000000000000000000060000008000000000004000c0000082880480c10000c04958920000000000000000010000400000000088480090190404890000082812402082482402092402000892420492c925968848a26049249a01000908000020800020924800000000000004020928a24900000000401800000000000000000000000000020000200000000000000800000000000200000000000000049000000000020000000000000100020000000000100100020a000000000000000000000000000000000000000000000000000200000000000000000000000000008000000000010000000000000680288041008000008640248008001000000000000001008000040000000000000000000000000000000000000000000000000000001009008001000408000010000000000102000000000000
  | 2 => 0x2000000000100000000000000000000000000002000000000000000000000000100000000000000000000000000000000824000000000000000000000400000000000000000000000000010000000400000000000000000000080000410000002000420000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000010490000000000000000000004000000000010000000000000006100002422000080080000400000000002000c9001248240000240000009000000000000000000000000000001000041000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000209000240000001000000400040000000000400000000000000000000020010000000000000000000000000
  | 3 => 0x400000000000000000000000000000120000000000000000000000000000000000000000000000000000000000c00000002090000000000000000000000000000002000000400010000000000000000000000000000000000000000000000000000000000000000000000000002080010000000000000000100000000000000000000000000000000000000000000000000000c000000000001000000000000000000000000800000020400000000004024204000920101820900000100b2010922955112910000000000000490000000400000000000490000010080000000020000000002001082000000480000c900900009004800020000020021120920100020004920124a2090002402082080000400000120480482110090490592412496080d10402910512488804914124924d0000400000208012000000000040040000000040249048200000000000200000000000000001000040248202210241041000008000003000004000600
  | 4 => 0x800124900000000000000000000000000000000000000000008000004000000000000000100000000008108204200000000000268140000004044929024020000004000020000000900100000000000100000024824904101b241008241049200209001000040049008048001000208001000000200000008000000009001000400000000408280000000000001000040008041001241000008000048000000000000000040000000000001000000000000040049200000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000220009041001240041000000209000000000000008000000000040448000001000000000000000000000080000000000248040040000000000000000000000000800000400000000000000000000011018000000000000000000000000
  | 5 => 0x28000000000000000000000000000004000000000000000000008000000000000000000100000000000000000000000000000000100004000000000000000000000000000000000000000000000000048000000000000000000000000000000000000000000000000000000000000000a0104800000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000080084090000000010000000000000000000000000000000000006180000400400000490010080002c9041040040008242000000000000000400000008040009008000249049001609008040009449000040000001000000000000000000000000000000000000000000000000000000280000000000000000000000000000210008200000000000000000000000000000000000000000001000000008000000040000000000000000000000000000000000000000
  | 6 => 0x2080002410100080000002412400010006002002480000000000080002592000080124922024a94a244920a44800000000000000020000000000124800000000000000100000000000000100000000104900000000000800104000000000000000824200000000000000000020100020c20004000000000000104000000001924824028900000025109000824100000020000000000004000020044124004804000800000020000000120820000804820204020800000024900024004004020000000000100000000000045220804a00120024040900020100924900164804900924124960020000340800100020a2892010892482001020004924894004124904824030800010000884580006002002000000820000000000000000000080000010000000000000000080002490410082402400002010000000000000002000000000000000000000000000000000080000000090080410400400116482802480490080480800000002000000000010180000000000040000000c0000
  | 7 => 0x80000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000452000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000040000000000000000000003000000000000000200048000000000000000000000000040000000000000008000000000000000000200000000000001000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000200000000000200310000201400000012003000000000000000000000080040003090210400000000000000000000000000000000000000000400000000000000000000000000000000000000000000000018000008000000000000001288492000000000000000000000040000000000000000000000040000000001000240014000000000000
  | 8 => 0x100000000000000000000000000800000924804000000000000000000002000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000004010000804920924900904920900000121100000000000004020800000000000000400004000001804c0010000000000000000010002880400000080000090000000000000000000000000000000000000000000100000000000002000000002092000010000080000000000000000000000000000000000000000000000000001000000000000800000000000002000002000000000000000080000000880404c1000000000000000000000000000002000000000000000000
  | 9 => 0x20000000000000000000000000020020000924104800000000000000000000020000000000000000000000000000000000000000100000000000000000000000a0000000000080000000000000000000000000010000010522000000020000000100010520120090100000000000000000000000106c20010800000000000010004512410504902482002000000080004c1010000000208000000001009249000001000000000000000000000008000000000000208040049249008009200619241048248200241249249249249448040249000001001450249249049241049249209040241249249249249249249249049449249049249249000000000040000000000000200249000008240000400000000000200080411200202040000000001000000000000008000000209008040200001049000048241008000000000200000000001200008650008000008249008000209200249049
  | 10 => 0x2000000404402490080000000000000080000000000080000000080000000000000000002180000000000000000000000000000000c060000000000800000800000004000824100000800020000000021a2010010090080400010002002000490020000000400000000000000000000000800000000000002000010002002490002000000002490490082480000080c024800020000100020124928104800000000100000000000000800000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000020200000000000000000000000000000000000000000100000000000000220028a000040210000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000200000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 11 => 0x24000000000000000000000000000000800020105b00800000000004000000000000020000004920000000000000100000000000800020000000000000000000004200000000000000000000000000000000000000000000000000000000000100000000000000000000004004900800000000001000000000000900000000400000000100004920124924924824900824900820000900110000000900941b008001000000000000001200049008000008000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000040290000080410000000000000000000000000600000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000
  | 12 => 0x100024120024000000000024924920024124844924924020920044a4920400400012512482482492492492482892492010002002492002092482490000094c12002092080002090492082410410c004020000000001848120100000820000020021224a24924800824a2412480502000000040020000004924924502482800004002822900804820024000180100000000012000000102004416000000016c00d104000020000000000001000200000000020000000000000000000020000000824900800000000100000000000020100000000000000000020800124904924920900900824920100024100820800004900104000000004000000000000100824120924924920900000028004004000100000024904924824904004020000900000000004000020000000020024900104024900900100028924904028168120020a000049040008249000240008200211008001200000000200000000000008000000048040641000000000000000000000020008001000001003000000000
  | 13 => 0x20900124924920020020900124124925150a2492512492490000002010082492482512080082480c00402002412492480492492492492492492492494422892492c924928924d24928949249249229229128aa4928a70a28924924a2522892892492414482410400002092010000082480010010000002002492492092490492492492490402492492092492492482490000400010400400000c90482480080082402492492492410082090482480010000000412490012492490482490490000000400000000002482092100000000000000000400000000000000000000400080000002000610400000080000000000002000c020a00000800100000004020904920964924925120921025124908025220001024928905240000020004900924924824924924904124924a2482490402492492492492092490494c820824800800804000900020924b0002000c820004800024120020120924104920000000924920a040249251249249209248200000048241049049041209209001009040
  | 14 => 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000002000000000000000000000802400002224000000000400014000000000000024120000030000000000800000000000810000000000000000000020000080000000030024902000800800000020000000000000000000000000000000000000000000000000000000000000000008000000000800000000000000000000000000000000000000000000000000000000000000006000000002000c06410000000004000000c300000000004000000000000000000800800024024825020049228a00000148800820a040040000200000000000000000008000000000000000000000000000000000000000000000008000000000000000000001000000248001002420040000000000000000000000
  | 15 => 0x2000000000000000000000000000082c800100100000000000000000000000000001000000000000000000000024100100020000004000000024804000000824165b04824800020000000000000000000000020008900100100000000000000000000000000000000000000000000000008000000000000000000020000000000000004040129220000000000000000000000000000000000000001000000000000000000000000000000000100000000000000000000000000000000000100000824100924924124920000000000000124100100100800000000020000004920800000000100000020000000000000000800000000004000000001800000000000000000004300020000004000020904100100000004421b4186080002492412412480080002012482410412692496090082482002410402402410400002000000080000000000080002000002492492090404d16db249049000001009209209008249249249249248240008000240241000200000000000001241208
  | _ => 0
private def score5 (i : Nat) := min 5 ((packedRanks (i >>> 10) >>> (3*(i%1024))) % 8)

set_option exponentiation.threshold 200000 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private theorem rank_certificate_five : rankCertificate 14 5 score5=true := by decide
/-- Count black center readings in a specified temporal interval. -/
def blackReadings (b : Nat → Bool) (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => blackReadings b a n + (if b (a+n) then 1 else 0)

private theorem rank_telescope (b : Nat → Bool) (r k : Nat) (rank : Nat → Nat)
    (cert : rankCertificate r k rank=true) (a n : Nat)
    (cheap : ∀ t, a≤t → t<a+n → Budget (fun j => b (t+j)) k) :
    blackReadings b a n + rank (label (readingBlock (fun j => b (a+n+j)) r)) ≤
      rank (label (readingBlock (fun j => b (a+j)) r)) := by
  induction n with
  | zero => simp [blackReadings]
  | succ n ih =>
    have here := rank_step _ r k rank cert (cheap (a+n) (by omega) (by omega))
    have prior := ih (fun t low high => cheap t low (by omega))
    have shifts : shift (fun j => b (a+n+j)) = fun j => b (a+(n+1)+j) := by
      funext j; exact congrArg b (show a+n+(j+1)=a+(n+1)+j by omega)
    change (if b (a+n) then 1 else 0) + rank (label (readingBlock (shift (fun j => b (a+n+j))) r))
      ≤ rank (label (readingBlock (fun j => b (a+n+j)) r)) at here
    rw [shifts] at here
    rw [blackReadings]; omega

private theorem cofinal_blacks (b : Nat → Bool)
    (more : ∀ A, ∃ t, A≤t ∧ b t=true) (a m : Nat) : ∃ n, m≤blackReadings b a n := by
  have monotone (n d : Nat) : blackReadings b a n ≤ blackReadings b a (n+d) := by
    induction d with
    | zero => exact Nat.le_refl _
    | succ d ih => rw [Nat.add_succ,blackReadings]; omega
  induction m with
  | zero => exact ⟨0,Nat.zero_le _⟩
  | succ m ih =>
    obtain ⟨n,bound⟩ := ih
    obtain ⟨t,late,black⟩ := more (a+n)
    let d := t-(a+n)
    have eq : a+(n+d)=t := by dsimp [d]; omega
    refine ⟨(n+d)+1,?_⟩
    rw [blackReadings,eq,black]; simp only [ite_true]
    have := monotone n d
    omega

private theorem escape_of_rank (b : Nat → Bool) (r k : Nat) (rank : Nat → Nat)
    (cert : rankCertificate r k rank=true)
    (more : ∀ A, ∃ t, A≤t ∧ b t=true) (a : Nat) :
    ∃ t, a≤t ∧ ¬Budget (fun j => b (t+j)) k := by
  apply Classical.byContradiction
  intro fail
  have cheap (t : Nat) (late : a≤t) : Budget (fun j => b (t+j)) k :=
    Classical.byContradiction (fun no => fail ⟨t,late,no⟩)
  obtain ⟨n,large⟩ := cofinal_blacks b more a (rank (label (readingBlock (fun j => b (a+j)) r))+1)
  have := rank_telescope b r k rank cert a n (fun t ht _ => cheap t ht)
  omega

/-- Any finite nonzero Rule 30 orbit escapes the five-cell trace budget
arbitrarily late. This applies to minimum realizing population, independently
of the population of the observed orbit. -/
theorem cofinal_budget_escape {x : Int → Bool}
    (fin : Rule30PeriodTwoSideways.FinConfig x) (nz : ∃ p, x p=true) (a : Nat) :
    ∃ t, a≤t ∧ ¬Budget (fun j => trace x (t+j)) 5 := by
  apply escape_of_rank (trace x) 14 5 score5 rank_certificate_five _ a
  intro A
  apply Classical.byContradiction
  intro bad
  apply Rule30FiniteConfigs.no_column_eventually_constant_finite fin nz 0
  refine ⟨A,false,fun t ht => ?_⟩
  cases eq : evol x t 0 with
  | false => rfl
  | true => exact (bad ⟨t,ht,eq⟩).elim

theorem cofinal_singleton_minimum_six (a : Nat) : ∃ t, a≤t ∧ 6≤singletonCost t := by
  have more (A : Nat) : ∃ t, A≤t ∧ Rule30Prize.center t=true := by
    apply Classical.byContradiction
    intro bad
    apply Rule30Prize.no_column_eventually_constant 0
    refine ⟨A,false,fun t ht => ?_⟩
    cases e : Rule30Jen.cell t 0 with
    | false => rfl
    | true => exact (bad ⟨t,ht,e⟩).elim
  obtain ⟨t,ht,no⟩ := escape_of_rank _ 14 5 score5 rank_certificate_five more a
  refine ⟨t,ht,?_⟩
  have cost := (singleton_cost_spec t).1
  by_cases h : singletonCost t≤5
  · obtain ⟨s,size,eq⟩ := cost
    exact (no ⟨s,Nat.le_trans size h,eq⟩).elim
  · omega

/-- A quantitative choice of the subsequence. Every interval containing
six black center readings contains an age whose entire tail costs at least six. -/
theorem six_black_force_six (a n : Nat) (black : 6≤blackReadings Rule30Prize.center a n) :
    ∃ t, a≤t ∧ t<a+n ∧ 6≤singletonCost t := by
  apply Classical.byContradiction
  intro no
  have cheap (t : Nat) (lo : a≤t) (hi : t<a+n) :
      Budget (fun j => Rule30Prize.center (t+j)) 5 := by
    obtain ⟨s,size,eq⟩ := (singleton_cost_spec t).1
    have small : singletonCost t≤5 := by
      by_cases v : 6≤singletonCost t
      · exact (no ⟨t,lo,hi,v⟩).elim
      · omega
    exact ⟨s,Nat.le_trans size small,eq⟩
  have bound := rank_telescope _ 14 5 score5 rank_certificate_five a n cheap
  have cap (i : Nat) : score5 i ≤ 5 := Nat.min_le_left _ _
  have := cap (label (readingBlock (fun j => Rule30Prize.center (a+j)) 14))
  omega


/-- A local potential on temporal words. The condition quantifies over all
realizations, with no requirement that successive minimizers evolve into each other. -/
def WindowRank (k : Nat) : Prop :=
  ∃ (r : Nat) (potential : List Bool → Nat) (C : Nat), (∀ w, potential w≤C) ∧
    ∀ b, Budget b k → (if b 0 then 1 else 0)+potential (readingBlock (shift b) r)≤potential (readingBlock b r)

theorem ranked_intervals (k : Nat) (ranked : WindowRank k) :
    ∃ C, ∀ b a n, (∀ t, a≤t → t<a+n → Budget (fun j => b (t+j)) k) →
      blackReadings b a n ≤ C := by
  obtain ⟨r,F,C,cap,step⟩ := ranked
  refine ⟨C,fun b a n cheap => ?_⟩
  have telescopes : blackReadings b a n + F (readingBlock (fun j => b (a+n+j)) r)≤F (readingBlock (fun j => b (a+j)) r) := by
    induction n with
    | zero => simp [blackReadings]
    | succ n ih =>
      have left := ih (fun t l u => cheap t l (by omega))
      have right := step _ (cheap (a+n) (by omega) (by omega))
      change (if b (a+n) then 1 else 0)+F (readingBlock (shift (fun j => b (a+n+j))) r)≤_ at right
      have eq : shift (fun j => b (a+n+j))=fun j => b (a+(n+1)+j) := by
        funext j; exact congrArg b (show a+n+(j+1)=a+(n+1)+j by omega)
      rw [eq] at right
      rw [blackReadings]; omega
  have := cap (readingBlock (fun j => b (a+j)) r)
  omega

theorem five_has_window_rank : WindowRank 5 := by
  exact ⟨14,fun w => score5 (label w),5,fun _ => Nat.min_le_left _ _,
    fun b => rank_step b 14 5 score5 rank_certificate_five⟩

/-- A separate unconditional fact about the official singleton. -/
theorem singleton_black_cofinal (A : Nat) : ∃ t, A≤t ∧ Rule30Prize.center t=true := by
  apply Classical.byContradiction
  intro bad
  apply Rule30Prize.no_column_eventually_constant 0
  refine ⟨A,false,fun t ht => ?_⟩
  cases e : Rule30Jen.cell t 0 with
  | false => rfl
  | true => exact (bad ⟨t,ht,e⟩).elim

theorem singleton_arbitrarily_many_black (a m : Nat) :
    ∃ n, m≤blackReadings Rule30Prize.center a n := cofinal_blacks _ singleton_black_cofinal _ _

/-- Every certified budget is exceeded arbitrarily late in the singleton. -/
theorem cofinal_cost_of_rank {k : Nat} (ranked : WindowRank k) (a : Nat) :
    ∃ t, a≤t ∧ k<singletonCost t := by
  obtain ⟨C,bound⟩ := ranked_intervals k ranked
  obtain ⟨n,large⟩ := singleton_arbitrarily_many_black a (C+1)
  apply Classical.byContradiction
  intro none
  have cheap (t : Nat) (low : a≤t) (_ : t<a+n) : Budget (fun j => Rule30Prize.center (t+j)) k := by
    obtain ⟨s,sz,eq⟩ := (singleton_cost_spec t).1
    have h : singletonCost t≤k := by
      by_cases v : k<singletonCost t
      · exact (none ⟨t,low,v⟩).elim
      · omega
    exact ⟨s,Nat.le_trans sz h,eq⟩
  have := bound _ a n cheap
  omega

theorem all_ranks_suffice (h : ∀ k, WindowRank k) : Rule30Prize.Problem1 := by
  apply problem1_of_unbounded_minimum
  intro k
  obtain ⟨a,_,large⟩ := cofinal_cost_of_rank (h k) 0
  exact ⟨a,large⟩

/-- Sharp sufficient family, with the run hypothesis made explicit. -/
theorem all_black_runs_suffice
    (runs : ∀ m, ∃ a, ∀ j, j<2*m+1 → Rule30Prize.center (a+j)=true) : Rule30Prize.Problem1 := by
  apply problem1_of_unbounded_minimum
  intro m
  obtain ⟨a,run⟩ := runs m
  have bound := singleton_black_run_cost a _ run
  exact ⟨a,by omega⟩

private theorem block_congr (f g : Nat → Bool) (n : Nat) (h : ∀ j, j<n → f j=g j) :
    readingBlock f n=readingBlock g n := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [readingBlock,readingBlock,h 0 (by omega)]
    exact congrArg (_ :: ·) (ih (shift f) (shift g) (fun j hj => h (j+1) (by omega)))

/-- The black self-loop forces the required memory to grow with the budget.
Every rank satisfying the local condition must inspect at least 2k previous bits. -/
theorem rank_radius_lower (k r : Nat) (F : List Bool → Nat)
    (step : ∀ b, Budget b k → (if b 0 then 1 else 0)+F (readingBlock (shift b) r)≤F (readingBlock b r)) :
    2*k≤r := by
  apply Classical.byContradiction
  intro short
  obtain ⟨s,size,run⟩ := (sharp_black_prefix (r+1) k).mpr (by omega)
  let b := trace (line s)
  have e : readingBlock (shift b) r=readingBlock b r := by
    apply block_congr
    intro j hj
    exact (run (j+1) (by omega)).trans (run j (by omega)).symm
  have bound := step b ⟨s,size,rfl⟩
  have black : b 0=true := run 0 (by omega)
  rw [e,black] at bound; simp at bound; omega

end Rule30Submission.AncestralRigidity
