import Refinement

namespace Rule30Submission.CollectiveResiduals
open Ruliology.CellularAutomata Rule30Diagonals Rule30LeftReset
open Rule30Submission.GlobalRank Rule30Submission.NonlinearParity Rule30Submission.DiagonalRefinement

/-- Edge from one admissible ray length to another. The middle point on
the longer ray reads its endpoint minus the unmatched suffix. -/
def residual (m n : ℕ) := sample n m + sample n n
def overlap (m n : ℕ) := sample m m + sample n m
def lagBit (q h t : ℕ) := bit (rightLag q h t)

private theorem bx (a b : Bool) : bit (xor a b)=bit a+bit b := by cases a <;> cases b <;> decide
private theorem ba (a b : Bool) : bit (a && b)=bit a*bit b := by cases a <;> cases b <;> decide
private theorem bn (a : Bool) : bit (!a)=1+bit a := by cases a <;> decide
private theorem zero2 (a : F) : a+a=0 := CharTwo.add_self_eq_zero _

private theorem right_sample (m k : ℕ) : sample m k=bit (R (rightDepth m) (time m k)) := by
  unfold sample D R rightDepth time depth
  congr 2; omega

theorem residual_lag (m n : ℕ) (mn : m≤n) :
    residual m n=lagBit (2*(n-m)) (rightDepth n) (time n m) := by
  unfold residual lagBit rightLag
  rw [right_sample,right_sample,bx,show time n m+2*(n-m)=time n n by unfold time; omega]

/-- The temporal cocycle, also valid for unequal parts and transient input. -/
theorem lag_join (q r h t : ℕ) : lagBit (q+r) h t=lagBit q h t+lagBit r h (t+q) := by
  simp only [lagBit,rightLag,bx,Nat.add_assoc]
  linear_combination -zero2 (bit (R h (t+q)))

theorem lag_blocks (q h t k : ℕ) :
    lagBit (k*q) h t=∑ j ∈ Finset.range k, lagBit q h (t+j*q) := by
  induction k with
  | zero => simp [lagBit,rightLag,bit]
  | succ k ih => rw [Nat.succ_mul,lag_join,ih,Finset.sum_range_succ]

/-- All multiple-lag readings, even at different depths and ages, share
the very same input packet. Only the observation masks change. -/
def blockMask (q u k h t a : ℕ) :=
  ∑ j ∈ Finset.range k, packetWeight q u a (t+j*q) h

theorem shared_packet (q u : ℕ) (positive : 0<q) (one : 1≤u) (div : 2^u ∣ q)
    (k h t : ℕ) : lagBit (k*q) h t =
      ∑ a ∈ Finset.Ioc u (2*q), blockMask q u k h t a * lagBit q a 0 := by
  rw [lag_blocks]
  unfold blockMask lagBit
  conv_lhs =>
    enter [2,j]
    rw [residual_from_packet u q positive one div]
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]

/-- One central spatial translate of a fixed-lag reading. This is the
nonlinear correction to the temporal cocycle when the observation depth moves. -/
def drift (q i t : ℕ) :=
  lagBit q (i+2) t + bit (R i t) * lagBit q (i+1) t +
    bit (!R (i+1) (t+q)) * lagBit q i t

theorem shift_observation (q i t : ℕ) :
    lagBit q (i+2) (t+1) = lagBit q (i+1) t + drift q i t := by
  unfold drift lagBit
  rw [right_lag_step,bx,bx,ba,ba]
  rw [bn (R i t)]; ring

theorem translate_block (q i t s : ℕ) :
    lagBit q (i+1+s) (t+s)=lagBit q (i+1) t +
      ∑ j ∈ Finset.range s, drift q (i+j) (t+j) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [show i+1+(s+1)=i+s+2 by omega,←Nat.add_assoc,shift_observation,
      show i+s+1=i+1+s by omega,ih,Finset.sum_range_succ,add_assoc]

/-- A longer lag comprises k initial blocks followed by the translated
shorter-scale terminal block. The translated block is computed at the old lag. -/
theorem scale_transfer (q i t k s start : ℕ) (align : start+k*q=t+s) :
    lagBit ((k+1)*q) (i+1+s) start =
      lagBit q (i+1) t +
      (∑ j ∈ Finset.range k, lagBit q (i+1+s) (start+j*q)) +
      ∑ j ∈ Finset.range s, drift q (i+j) (t+j) := by
  rw [Nat.succ_mul,lag_join,lag_blocks,align,translate_block]; ring

/-- Specialization to actual successive rays whose length gaps have ratio k+1.
At dyadic exponent step e this ratio is 2^e. -/
theorem successive_residuals (m n p k : ℕ) (mn : m≤n) (np : n≤p)
    (ratio : p-n=(k+1)*(n-m)) :
    let q := 2*(n-m)
    let s := 4*(p-n)
    residual n p=residual m n +
      (∑ j ∈ Finset.range k, lagBit q (rightDepth p) (time p n+j*q)) +
      ∑ j ∈ Finset.range s, drift q (rightDepth n-1+j) (time n m+j) := by
  dsimp only
  let q := 2*(n-m)
  have scale : 2*(p-n)=(k+1)*q := by dsimp [q]; rw [ratio]; ring
  have age : time p n+k*q=time n m+4*(p-n) := by
    have h : 2*(p-n)=k*q+q := by rw [scale,Nat.succ_mul]
    dsimp [q,time] at *; omega
  have depth : rightDepth n-1+1+4*(p-n)=rightDepth p := by unfold rightDepth; omega
  have result := scale_transfer q (rightDepth n-1) (time n m) k (4*(p-n)) (time p n) age
  rw [depth,show rightDepth n-1+1=rightDepth n by unfold rightDepth; omega] at result
  rw [residual_lag _ _ np,residual_lag _ _ mn,scale]
  exact result

theorem geometric_gaps (i j e : ℕ) :
    lengthAt i (j+e+e)-lengthAt i (j+e)=2^e*(lengthAt i (j+e)-lengthAt i j) := by
  unfold lengthAt
  simp only [pow_add,Nat.add_sub_add_left]
  have pos := Nat.two_pow_pos e
  have le : 2^j ≤ 2^j*2^e := Nat.le_mul_of_pos_right _ pos
  rw [Nat.mul_sub_left_distrib]
  rw [Nat.mul_comm (2^e) (2^j*2^e),Nat.mul_comm (2^e) (2^j)]

/-- At arbitrary scales a residual triangle has a definite defect, namely
the four corner readings on its two longer rays. -/
theorem triangle_defect (m n p : ℕ) :
    residual m n + residual n p + residual m p =
      difference n p m + difference n p n := by
  unfold residual difference
  linear_combination zero2 (sample p p)

theorem total_cocycle (m n p : ℕ) :
    (overlap m n+residual m n)+(overlap n p+residual n p)=overlap m p+residual m p := by
  unfold overlap residual
  linear_combination zero2 (sample n m) + zero2 (sample n n) +
    zero2 (sample p n) - zero2 (sample p m)

/-- At a fixed short endpoint, moving the reference arbitrarily far out on
a dyadic family eventually reads one fixed phase of that left diagonal. -/
theorem distant_bridge (i k u b c : ℕ) (band : depth k≤6*u) (ub : u≤b+1)
    (bc : b≤c) (aged : 10*(2^u-1)≤time (lengthAt i b) k) :
    sample (lengthAt i c) k=sample (lengthAt i b) k := by
  apply shared_at_improved_onset _ _ _ _ band aged
  have tick (v : ℕ) : time (lengthAt i v) k=2^(v+1)+(10+2*2^i+2*k) := by unfold time lengthAt; ring
  have d1 : 2^u ∣ 2^(b+1) := pow_dvd_pow 2 ub
  have d2 : 2^u ∣ 2^(c+1) := pow_dvd_pow 2 (by omega)
  obtain ⟨n,hn⟩ := Nat.dvd_sub d2 d1
  have le : 2^(b+1)≤2^(c+1) := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨n,?_⟩
  rw [tick,tick,Nat.mul_comm n]; omega

/-- No unknown endpoints or gate sums survive this four-comparison identity.
It holds simultaneously for all short indices up to K. -/
theorem late_rectangle (i K u b c m n : ℕ) (mk : m≤K) (nk : n≤K)
    (band : depth K≤6*u) (ub : u≤b+1) (bc : b≤c)
    (aged : 10*(2^u-1)≤time (lengthAt i b) 0) :
    residual m (lengthAt i b)+residual m (lengthAt i c) =
    residual n (lengthAt i b)+residual n (lengthAt i c) := by
  have common (k : ℕ) (hk : k≤K) : sample (lengthAt i c) k=sample (lengthAt i b) k := by
    apply distant_bridge i k u b c (by unfold depth at *; omega) ub bc
    unfold time at *; omega
  unfold residual
  rw [common _ mk,common _ nk]
  linear_combination zero2 (sample (lengthAt i b) m) - zero2 (sample (lengthAt i b) n)

/-- Half-plane stabilization has an explicit exponent threshold. -/
theorem eventual_rectangle (i K : ℕ) :
    ∀ b≥(depth K+5)/6+3, ∀ c≥b, ∀ m≤K, ∀ n≤K,
      residual m (lengthAt i b)+residual m (lengthAt i c)=
      residual n (lengthAt i b)+residual n (lengthAt i c) := by
  intro b hb c hc m hm n hn
  let u := (depth K+5)/6
  apply late_rectangle i K u b c m n hm hn (by dsimp [u]; omega) (by dsimp [u]; omega) hc
  have big : 2^(u+3)≤2^b := Nat.pow_le_pow_right (by decide) hb
  rw [pow_add] at big
  norm_num at big
  calc 10*(2^u-1) ≤ 2*(2^u*8) := by omega
       _ ≤ 2*2^b := Nat.mul_le_mul_left _ big
       _ ≤ 2*lengthAt i b := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
       _ ≤ time (lengthAt i b) 0 := by unfold time; omega


/-- A common distant reference changes every stabilized residual row by
precisely the same terminal increment. -/
theorem remote_increment (i m u b c : ℕ) (band : depth m≤6*u)
    (ub : u≤b+1) (bc : b≤c) (aged : 10*(2^u-1)≤time (lengthAt i b) m) :
    residual m (lengthAt i b)+residual m (lengthAt i c)=
    sample (lengthAt i b) (lengthAt i b)+sample (lengthAt i c) (lengthAt i c) := by
  unfold residual
  rw [distant_bridge i m u b c band ub bc aged]
  linear_combination zero2 (sample (lengthAt i b) m)

/-- XOR any finite collection before reading the common packet. -/
theorem collective_packet (q u N : ℕ) (pos : 0<q) (one : 1≤u) (div : 2^u ∣ q)
    (k h t : ℕ → ℕ) :
    (∑ x ∈ Finset.range N, lagBit (k x*q) (h x) (t x)) =
    ∑ a ∈ Finset.Ioc u (2*q),
      (∑ x ∈ Finset.range N, blockMask q u (k x) (h x) (t x) a) * lagBit q a 0 := by
  simp_rw [shared_packet q u pos one div]
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]

/-- If the combined transport mask reads only the known black outer packet
bit, then the collective residual parity is one. No individual survival
hypothesis occurs. -/
theorem outer_packet_certificate (q u N : ℕ) (pos : 0<q) (one : 1≤u) (div : 2^u ∣ q)
    (room : u<2*q) (k h t : ℕ → ℕ)
    (mask : ∀ a ∈ Finset.Ioc u (2*q),
      (∑ x ∈ Finset.range N,blockMask q u (k x) (h x) (t x) a)=if a=2*q then 1 else 0) :
    (∑ x ∈ Finset.range N,lagBit (k x*q) (h x) (t x))=1 := by
  rw [collective_packet q u N pos one div k h t]
  calc _ = ∑ a ∈ Finset.Ioc u (2*q), (if a=2*q then (1:F) else 0)*lagBit q a 0 := by
         apply Finset.sum_congr rfl; intro a ha; rw [mask a ha]
       _ = 1 := by
         simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_Ioc,
           room,le_refl,true_and,ite_true]
         unfold lagBit; rw [(right_lag_packet q pos).1]; rfl

/-- Unequal collective overlap and residual parities force a genuine
singleton endpoint difference at one of the selected actual comparisons. -/
theorem collective_witness (N : ℕ) (m n : ℕ → ℕ)
    (bad : (∑ x ∈ Finset.range N,overlap (m x) (n x)) ≠
      ∑ x ∈ Finset.range N,residual (m x) (n x)) :
    ∃ x<N, sample (m x) (m x)≠sample (n x) (n x) := by
  by_contra! equal
  apply bad
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.mem_range] at hx
  unfold overlap residual
  rw [equal x hx,add_comm]

/-- Any closed chain of full comparisons has zero total parity, whatever
the residuals do along its edges. -/
theorem closed_chain (N : ℕ) (v : ℕ → ℕ) (closed : v N=v 0) :
    ∑ x ∈ Finset.range N,(overlap (v x) (v (x+1))+residual (v x) (v (x+1)))=0 := by
  have path (l : ℕ) : (∑ x ∈ Finset.range l,
      (overlap (v x) (v (x+1))+residual (v x) (v (x+1))))=
        sample (v 0) (v 0)+sample (v l) (v l) := by
    induction l with
    | zero => simp [zero2]
    | succ l ih =>
      rw [Finset.sum_range_succ,ih]
      unfold overlap residual
      linear_combination zero2 (sample (v l) (v l)) + zero2 (sample (v (l+1)) (v l))
  rw [path,closed,zero2]

private theorem endpoint (m : ℕ) : sample m m=C (4*m+2) := by
  unfold sample D C U time depth
  rw [show 2*m+2+2*m=4*m+2 by omega]
  congr 2; omega

/-- The precise qualification boundary for the collective strategy. Each
family may use its own number of comparisons and onset-dependent exponents. -/
theorem problem1_of_collective
    (force : ∀ M d : ℕ, 0<d → ∃ (N : ℕ) (i j : ℕ → ℕ),
      (∀ x < N, 6 ≤ i x ∧ M ≤ i x + 2 ∧ i x ≤ j x ∧ d ∣ j x - i x) ∧
      (∑ x ∈ Finset.range N, overlap (lengthAt (i x) (j x)) (lengthAt (i x) (j x+2*d))) ≠
      (∑ x ∈ Finset.range N, residual (lengthAt (i x) (j x)) (lengthAt (i x) (j x+2*d)))) :
    Rule30Prize.Problem1 := by
  apply problem1_of_strip_mismatch
  intro M d hd
  obtain ⟨N,i,j,aligned,bad⟩ := force M d hd
  obtain ⟨x,hx,ne⟩ := collective_witness _ _ _ bad
  obtain ⟨hi,hm,ij,dj⟩ := aligned _ hx
  refine ⟨i x,j x,hi,hm,ij,dj,?_⟩
  intro equal
  rw [endpoint,endpoint] at ne
  have e := readout_without_prefix (i x) (j x) (j x+2*d) (by omega) (by omega)
  rw [equal,zero2] at e
  generalize C (4*lengthAt (i x) (j x)+2)=a at *
  generalize C (4*lengthAt (i x) (j x+2*d)+2)=b at *
  fin_cases a <;> fin_cases b <;> first | exact ne rfl | contradiction

/-- A genuine singleton triangle need not have zero residual parity.
Its first length is zero and lies outside the prize exponent family. -/
theorem triangle_control :
    residual 0 516+residual 516 1284+residual 0 1284=1 := by
  rw [triangle_defect]
  unfold difference
  have base (m : ℕ) : sample m 0=0 := by
    unfold sample depth time
    have h := D_step 0 (2*m+1)
    rw [D_zero,D_one] at h
    rw [show 2*m+2+2*0=2*m+1+1 by omega]
    change bit (D 2 (2*m+1+1))=0
    rw [h]
    rfl
  obtain ⟨_,⟨old,mid,_⟩,_⟩ := endpoint_controls
  rw [base,base,old,mid]; decide

/-- First admissible triangle on the even progression beginning at I=8.
The additional earlier bridge is directly computed against the kernel-certified row. -/
theorem admissible_triangle_control :
    residual 132 324=1 ∧ residual 324 1092=0 ∧ residual 132 1092=1 := by
  have extra : sample 1092 132=0 := by
    unfold sample D
    rw [←Rule30Window.row_testBit _ _ le_rfl]
    decide +kernel
  obtain ⟨⟨_,bridge,short⟩,_,⟨longBridge,long⟩⟩ := endpoint_controls
  unfold residual
  rw [bridge,short,longBridge,long,extra]; decide


/-- Raising both reference exponents by r multiplies the suffix lag by 2^r,
with the first exponent i held fixed. -/
theorem family_lag (i b e r : ℕ) :
    2*(lengthAt i (b+r+e)-lengthAt i (b+r)) =
    2^r*(2*(lengthAt i (b+e)-lengthAt i b)) := by
  unfold lengthAt
  simp only [Nat.add_sub_add_left,pow_add]
  rw [show 2^b*2^r*2^e=2^r*(2^b*2^e) by ring,Nat.mul_comm (2^b) (2^r),
    ←Nat.mul_sub_left_distrib]
  ring

/-- One fixed finite packet reads the entire actual exponent family at all
shifts, including every successive block of any chosen exponent progression. -/
theorem dyadic_residual_sequence (i b e r u : ℕ)
    (pos : 0<2*(lengthAt i (b+e)-lengthAt i b)) (one : 1≤u)
    (div : 2^u ∣ 2*(lengthAt i (b+e)-lengthAt i b)) :
    let q := 2*(lengthAt i (b+e)-lengthAt i b)
    let m := lengthAt i (b+r)
    let n := lengthAt i (b+r+e)
    residual m n = ∑ a ∈ Finset.Ioc u (2*q),
      blockMask q u (2^r) (rightDepth n) (time n m) a * lagBit q a 0 := by
  dsimp only
  have order : lengthAt i (b+r)≤lengthAt i (b+r+e) := by
    unfold lengthAt
    exact Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) (by omega)) _
  rw [residual_lag _ _ order,family_lag,shared_packet _ _ pos one div]

/-- Adding arbitrary reference labels leaves every test of the four-corner
identity unchanged. This algebraic limitation does not require realizing
those new labels by a singleton orbit. -/
theorem rectangle_blind_to_labels (a b c d x y : F) :
    ((a+x)+(b+y)=(c+x)+(d+y)) ↔ a+b=c+d := by
  constructor <;> intro h <;> linear_combination h

end Rule30Submission.CollectiveResiduals
