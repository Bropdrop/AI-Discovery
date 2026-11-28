import Ruliology.CellularAutomata.Rule30Prize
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

private def fromAge (a : Nat) (t : Nat) := Rule30Prize.center (a+t)
private def ageThree : List Int := [-3,-2,0,1,2,3]
private def ageFour : List Int := [-4,-3,0,4]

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

private def ageTwo : List Int := [-2,-1,2]
private def ageThreeTwin : List Int := [-3,-2,0,1,2,4]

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

end Rule30Submission.AncestralRigidity
