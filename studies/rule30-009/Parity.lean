import Base008
import Ruliology.CellularAutomata.Rule30FiniteDiagonals

namespace Rule30Submission.NonlinearParity
open Ruliology.CellularAutomata Rule30Jen Rule30Prize Rule30Diagonals Rule30Realization
open Rule30Submission.GlobalRank Rule30Submission.SourceGraph

/-- Four cells, beginning immediately to the right of the carried bit. -/
def gate (a b c d : Bool) := (a == b) && (c || d)

theorem two_tick_gate (l a b c d : Bool) :
    rule (rule l a b) (rule a b c) (rule b c d)=xor l (gate a b c d) := by
  cases l <;> cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- Two local probes identify the OR function among all four-entry right inputs
of quiescent left-permutive binary rules. Both test the same two-tick gate. -/
theorem identifies_rule (f : Bool → Bool → Bool) (white : f false false=false)
    (right : f false (f false true)=true)
    (middle : f (f false true) (f true false)=true) :
    ∀ b c, f b c=(b || c) := by
  have fr : f false true=true := by
    cases h : f false true
    · rw [h,white] at right; contradiction
    · rfl
  rw [fr] at middle
  have fl : f true false=true := by
    cases h : f true false
    · rw [h,h] at middle; contradiction
    · rfl
  rw [fl] at middle
  intro b c
  cases b <;> cases c <;> assumption

/-- Quiescent left-permutive rules admit a unique representation a XOR f(b,c).
Agreement with this five-cell square identifies the original rule inside that class. -/
theorem gate_characterizes_rule (f : Bool → Bool → Bool) (white : f false false=false)
    (square : ∀ l a b c d : Bool,
      xor (xor l (f a b)) (f (xor a (f b c)) (xor b (f c d)))=xor l (gate a b c d)) :
    ∀ b c, f b c=(b || c) := by
  apply identifies_rule f white
  · simpa [white,gate] using square false false false false true
  · simpa [white,gate] using square false false false true false

theorem controls_fail_gate :
    let two := fun (f : Bool → Bool → Bool → Bool) l a b c d => f (f l a b) (f a b c) (f b c d)
    let r102 := fun (_ : Bool) b c => xor b c
    let r150 := fun a b c => xor (xor a b) c
    let expected := xor false (gate false true false false)
    two r102 false false true false false≠expected ∧
    two r150 false false true false false≠expected := by decide

private theorem bit_xor (a b : Bool) : bit (xor a b)=bit a+bit b := by cases a <;> cases b <;> decide
private theorem twice (a : F) : a+a=0 := CharTwo.add_self_eq_zero _
private theorem cell_step (t : ℕ) (x : ℤ) : cell (t+1) x=rule (cell t (x-1)) (cell t x) (cell t (x+1)) := rfl

theorem gate_transport (t : ℕ) (x : ℤ) : U (t+2) (x+2)=U t x+
    bit (gate (cell t (x+1)) (cell t (x+2)) (cell t (x+3)) (cell t (x+4))) := by
  unfold U
  simp only [cell_step]
  rw [show x+2-1-1=x by omega,show x+2-1=x+1 by omega,show x+1+1=x+2 by omega,
      show x+2+1+1=x+4 by omega,show x+2+1-1=x+2 by omega,show x+2+1=x+3 by omega]
  rw [two_tick_gate,bit_xor]

def time (m k : ℕ) := 2*m+2+2*k
def depth (k : ℕ) := 2+4*k
def sample (m k : ℕ) := bit (D (depth k) (time m k))
def site (m k : ℕ) : ℤ := (depth k:ℤ)-time m k
def pulse (m k : ℕ) := bit (gate (cell (time m k) (site m k+1)) (cell (time m k) (site m k+2))
                                  (cell (time m k) (site m k+3)) (cell (time m k) (site m k+4)))

theorem ray_step (m k : ℕ) : sample m (k+1)=sample m k+pulse m k := by
  change U (time m (k+1)) (site m (k+1))=U (time m k) (site m k)+pulse m k
  have t : time m (k+1)=time m k+2 := by unfold time; omega
  have d : site m (k+1)=site m k+2 := by unfold site time depth; omega
  rw [t,d]
  exact gate_transport _ _

/-- At any cut the remainder is a parity on a width-four strip. -/
def strip (m cut len : ℕ) := ∑ k ∈ Finset.range len, pulse m (cut+k)

theorem ray_segment (m cut len : ℕ) :
    sample m (cut+len)=sample m cut+strip m cut len := by
  induction len with
  | zero => simp [strip]
  | succ len ih =>
    rw [←Nat.add_assoc,ray_step,ih,add_assoc]
    simp [strip,Finset.sum_range_succ]

private theorem ray_end (m : ℕ) : sample m m=C (4*m+2) := by
  unfold sample D C U time depth
  rw [show 2*m+2+2*m=4*m+2 by omega]
  congr 2; omega

/-- The two endpoints 18+2^i+2^j and 18+2^i+2^b are written as 4m+2.
Use exponents shifted by two in the parameters below. -/
def lengthAt (i j : ℕ) := 4+2^i+2^j
/-- Move an eventual short clock back to any age at which a known multiple of it
is already running. Here the known multiple is twice the desired period. -/
private theorem repeat_period {f : ℕ → Bool} {T P : ℕ} (clock : ∀ t≥T, f (t+P)=f t)
    (t n : ℕ) (ht : T ≤ t) : f (t+n*P)=f t := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul,←Nat.add_assoc,clock _ (by omega),ih]

private theorem shorten_onset {f : ℕ → Bool} {T P : ℕ} (pos : 0<P)
    (long : ∀ t≥T, f (t+2*P)=f t) (short : Rule30LeftReset.EvPer f P) :
    ∀ t≥T, f (t+P)=f t := by
  obtain ⟨B,after⟩ := short
  intro t ht
  have ge : B ≤ B*(2*P) := Nat.le_mul_of_pos_right B (by omega)
  calc f (t+P)=f (t+P+B*(2*P)) := (repeat_period long _ B (by omega)).symm
       _ = f (t+B*(2*P)) := by
         rw [show t+P+B*(2*P)=t+B*(2*P)+P by omega,after _ (by omega)]
       _ = f t := repeat_period long _ B ht

def ready (depthMax P T : ℕ) := ∀ j ≤ depthMax, ∀ t≥T, D j (t+P)=D j t

private theorem advance_clock {n u T : ℕ} (old : ready n (2^u) T) (room : n+1 ≤ 6*u) :
    ready (n+1) (2^u) (T+2^u) := by
  intro j hj t ht
  by_cases prev : j ≤ n
  · exact old j prev t ((Nat.le_add_right T _).trans ht)
  have idx : j=n+1 := by omega
  rcases n with _|k
  · subst j
    have tpos : t≠0 := by have := Nat.two_pow_pos u; omega
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero tpos
    change D 1 (s+1+2^u)=D 1 (s+1)
    rw [show s+1+2^u=(s+2^u)+1 by omega,D_one,D_one]
  · have jdef : j=k+2 := by omega
    subst j
    let fn := fun t b => xor (D k t) (D (k+1) t || b)
    have forced : ∀ t≥T, fn (t+2^u)=fn t := by
      intro s hs; funext b; dsimp [fn]; rw [old _ (by omega) _ hs,old _ le_rfl _ hs]
    have long := transducer_periodic (fun s (_ : T ≤ s) => D_step k s) forced
    have short := Rule30LeftUnbounded.EvPer.of_dvd (Rule30LeftAntiPeriod.D_evPer_pow_div_six (k+2))
      (Nat.pow_dvd_pow 2 (show (k+2+5)/6 ≤ u by omega))
    exact shorten_onset (by positivity) long short t ht

/-- Explicit settling time for the known short common singleton clock.
All depths through 6u repeat with period 2^u by age 12*(2^u-1). -/
theorem short_clock_onset (u : ℕ) : ready (6*u) (2^u) (12*(2^u-1)) := by
  induction u with
  | zero =>
    intro j hj t _; have z : j=0 := by omega
    simp [z,D_zero]
  | succ u ih =>
    let P := 2^(u+1)
    let T := 12*(2^u-1)
    have start : ready (6*u) P T := by
      intro j hj t ht
      change D j (t+2^(u+1))=_
      rw [pow_succ,Nat.mul_two,←Nat.add_assoc,ih j hj (t+2^u) (ht.trans (Nat.le_add_right t _)),ih j hj t ht]
    have extend (r : ℕ) (hr : r ≤ 6) : ready (6*u+r) P (T+r*P) := by
      induction r with
      | zero => simpa using start
      | succ r ih' =>
        have more := advance_clock (u:=u+1) (ih' (by omega)) (by omega)
        simpa only [Nat.succ_mul,Nat.add_assoc] using more
    have stop := extend 6 le_rfl
    have pos := Nat.two_pow_pos u
    have ar : T+6*P=12*(2^(u+1)-1) := by dsimp [T,P]; rw [pow_succ]; omega
    rw [ar,show 6*u+6=6*(u+1) by omega] at stop
    exact stop

/-- Any entire settled west band of depth 6u can be trimmed from the source
comparison as soon as its clock divides the age separation. -/
theorem shared_short_clock (i j b k u : ℕ) (jb : j ≤ b) (scale : u ≤ j+1)
    (band : depth k ≤ 6*u) (aged : 12*(2^u-1) ≤ time (lengthAt i j) k) :
    sample (lengthAt i b) k=sample (lengthAt i j) k := by
  have tick (v : ℕ) : time (lengthAt i v) k=2^(v+1)+(10+2*2^i+2*k) := by unfold time lengthAt; ring
  have d1 : 2^u ∣ 2^(j+1) := pow_dvd_pow 2 scale
  have d2 : 2^u ∣ 2^(b+1) := pow_dvd_pow 2 (by omega)
  obtain ⟨n,hn⟩ := Nat.dvd_sub d2 d1
  have le : 2^(j+1) ≤ 2^(b+1) := Nat.pow_le_pow_right (by decide : 0<2) (by omega)
  have eq : time (lengthAt i b) k=time (lengthAt i j) k+n*2^u := by rw [tick,tick,Nat.mul_comm n]; omega
  unfold sample; rw [eq]
  exact congrArg bit (repeat_period (short_clock_onset u _ band) _ n aged)

def cutAt (j : ℕ) := (6*(j-3)-2)/4

private theorem cutoff_valid (j : ℕ) (large : 4 ≤ j) :
    depth (cutAt j) ≤ 6*(j-3) := by unfold depth cutAt; omega

theorem shared_boundary_sample (i j b k : ℕ) (jb : j ≤ b) (large : 4 ≤ j)
    (band : depth k ≤ 6*(j-3)) : sample (lengthAt i b) k=sample (lengthAt i j) k := by
  apply shared_short_clock i j b k (j-3) jb (by omega) band
  have shift : 2^(j+1)=16*2^(j-3) := by
    rw [show j+1=(j-3)+4 by omega,pow_add]; ring
  have tick : time (lengthAt i j) k=2^(j+1)+(10+2*2^i+2*k) := by unfold time lengthAt; ring
  rw [tick,shift]; omega

theorem shared_gate_prefix (i j b k : ℕ) (jb : j ≤ b) (large : 4 ≤ j) (early : k<cutAt j) :
    pulse (lengthAt i b) k=pulse (lengthAt i j) k := by
  have h := cutoff_valid j large
  have first := shared_boundary_sample i j b k jb large (by unfold depth at *; omega)
  have second := shared_boundary_sample i j b (k+1) jb large (by unfold depth at *; omega)
  rw [ray_step,ray_step,first] at second
  exact add_left_cancel second

def remainder (i j cut : ℕ) := strip (lengthAt i j) cut (lengthAt i j-cut)

theorem readout_without_prefix (i j b : ℕ) (jb : j ≤ b) (large : 4 ≤ j) :
    C (4*lengthAt i j+2)+C (4*lengthAt i b+2) =
    remainder i j (cutAt j)+remainder i b (cutAt j) := by
  let r := cutAt j
  have rj : r ≤ lengthAt i j := by
    have h : j-1<2^(j-1) := Nat.lt_two_pow_self
    have power : 2^j=2*2^(j-1) := by
      conv_lhs => rw [show j=(j-1)+1 by omega,pow_succ,Nat.mul_comm]
    calc r ≤ 2*j := by change (6*(j-3)-2)/4 ≤ 2*j; omega
         _ ≤ 2*2^(j-1) := Nat.mul_le_mul_left _ (by omega)
         _ = 2^j := power.symm
         _ ≤ lengthAt i j := Nat.le_add_left _ _
  have rb : r ≤ lengthAt i b := rj.trans (by unfold lengthAt; exact Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) jb) _)
  have read (v : ℕ) (h : r ≤ lengthAt i v) :
      C (4*lengthAt i v+2)=sample (lengthAt i v) r+remainder i v r := by
    rw [←ray_end,remainder,←ray_segment, Nat.add_sub_of_le h]
  rw [read _ rj,read _ rb,shared_boundary_sample i j b r jb large (cutoff_valid j large),add_add_add_comm,twice,zero_add]

private theorem read_entry (i j b : ℕ) (hi : 8 ≤ i) (ij : i ≤ j) (jb : j<b) :
    entry i j b=(if i=j then 1 else 0)+(C (age i+2^j)+C (age i+2^b)) := by
  obtain ⟨west,east,rest⟩ := actual_spatial_pivots i hi
  have wave (n : ℕ) (le : i ≤ n) :
      C (age i+2^n)+C (age i)=(if i=n then 1 else 0)+cone (2^n) (age i) 0 := by
    rw [dyadic_flux,flux]
    rcases eq_or_lt_of_le le with rfl|lt
    · rw [show U (age i) (-(2^i:ℕ):ℤ)=1 from west,show U (age i) (2^i:ℕ)=0 from east,add_zero,ite_eq_left rfl]
    · obtain ⟨w,e⟩ := rest n lt
      rw [show U (age i) (-(2^n:ℕ):ℤ)=0 from w,show U (age i) (2^n:ℕ)=0 from e,zero_add,ite_eq_right lt.ne]
  have left := wave j ij
  have right := wave b (by omega)
  rw [ite_eq_right (by omega : i≠b),zero_add] at right
  have solve (a b c u v k : F) (x : a+c=k+u) (y : b+c=v) : u+v=k+(a+b) := by
    linear_combination -x-y + twice c - twice k
  exact solve _ _ _ _ _ _ left right

private theorem ticks (i j : ℕ) : age (i+2)+2^(j+2)=4*lengthAt i j+2 := by
  unfold age lengthAt; ring

/-- The late nonlinear source at all aligned scales is the known diagonal bit plus
two post-cut four-cell-strip parities. Earlier gate observations cancel pointwise. -/
theorem shell_strip_identity (i j h : ℕ) (hi : 6 ≤ i) (ij : i ≤ j) (hp : 0<h) :
    shell (i+2) (j+2) h=(if i=j then 1 else 0)+
      (remainder i j (cutAt j)+remainder i (j+2*h) (cutAt j)) := by
  rw [show shell (i+2) (j+2) h=entry (i+2) (j+2) (j+2+2*h) from
    (late_cone_identity _ _ _ (by omega) (by omega)).symm,
    read_entry _ _ _ (by omega) (by omega) (by omega),
    show j+2+2*h=(j+2*h)+2 by omega,ticks,ticks,readout_without_prefix _ _ _ (by omega) (by omega)]
  simp only [Nat.add_left_inj]

theorem problem1_of_strip_mismatch
    (mismatch : ∀ M d : ℕ, 0<d → ∃ i j : ℕ, 6 ≤ i ∧ M ≤ i+2 ∧ i ≤ j ∧ d ∣ j-i ∧
      remainder i j (cutAt j)≠remainder i (j+2*d) (cutAt j)) : Rule30Prize.Problem1 := by
  apply problem1_of_shell_violation
  intro M d hd
  obtain ⟨i,j,hi,hm,ij,div,ne⟩ := mismatch M d hd
  refine ⟨i+2,j+2,d,by omega,hm,by omega,hd,by simpa using div,dvd_mul_left d 2,?_⟩
  have hit := shell_strip_identity i j d hi ij hd
  generalize remainder i j (cutAt j)=a at ne hit
  generalize remainder i (j+2*d) (cutAt j)=b at ne hit
  have diff : a+b=1 := by
    fin_cases a <;> fin_cases b <;> first | rfl | exact False.elim (ne rfl)
  rcases eq_or_lt_of_le ij with rfl|lt
  · left; exact ⟨rfl,by simpa [diff,twice] using hit⟩
  · right; refine ⟨by omega,?_⟩
    rw [hit,ite_eq_right lt.ne,diff,zero_add]; exact one_ne_zero

private theorem pulse_packed (m k : ℕ) :
    let t := time m k
    let row := Rule30Window.row t t
    let z := depth k
    pulse m k=bit (gate (row.testBit (z+1)) (row.testBit (z+2))
                         (row.testBit (z+3)) (row.testBit (z+4))) := by
  dsimp only
  have eq (s : ℕ) : (Rule30Window.row (time m k) (time m k)).testBit (depth k+s)=
      cell (time m k) (site m k+(s:ℤ)) := by
    rw [Rule30Window.row_testBit _ _ le_rfl]; congr 1; unfold site; omega
  rw [eq,eq,eq,eq]; rfl

/-- Both actual post-cut parities coincide although individual remaining gates
differ. This is an even-gap comparison on the specified singleton. -/
theorem local_difference_can_cancel :
    pulse 516 324≠pulse 1284 324 ∧ remainder 8 8 (cutAt 8)=remainder 8 10 (cutAt 8) := by
  constructor
  · rw [pulse_packed,pulse_packed]; decide +kernel
  · have hit := shell_strip_identity 8 8 1 (by decide) le_rfl (by decide)
    have trueReading := actual_even_controls.2
    change shell 10 10 1=(1:F)+(remainder 8 8 (cutAt 8)+remainder 8 10 (cutAt 8)) at hit
    rw [trueReading] at hit
    have sum := add_left_cancel (show (1:F)+0=1+(remainder 8 8 (cutAt 8)+remainder 8 10 (cutAt 8)) by rw [add_zero]; exact hit)
    exact add_right_cancel (show remainder 8 8 (cutAt 8)+remainder 8 10 (cutAt 8)=
      remainder 8 10 (cutAt 8)+remainder 8 10 (cutAt 8) by rw [←sum,twice])

end Rule30Submission.NonlinearParity
