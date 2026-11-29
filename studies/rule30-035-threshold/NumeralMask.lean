import R034
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Find

namespace Rule30Submission.NumeralMask

/-- The two tracks give the start flag and successive low-to-high binary
digits of the numerals 1, 2, 3, ... . -/
def width (n : Nat) := (n+1).log2+1
def base : Nat → Nat
  | 0 => 0
  | n+1 => base n+width n

private theorem grows : StrictMono base :=
  strictMono_nat_of_lt_succ (fun n=>by change base n<base n+((n+1).log2+1); omega)

def record (t : Nat) := Nat.findGreatest (fun n=>base n≤t) t
def flag (t : Nat) := decide (t=base (record t))
def digit (t : Nat) := (record t+1).testBit (t-base (record t))

private theorem bracket (t : Nat) : base (record t)≤t ∧ t<base (record t+1) := by
  have low := Nat.findGreatest_spec (P:=fun n=>base n≤t) (m:=0) (n:=t) (Nat.zero_le _) (Nat.zero_le _)
  refine ⟨low,?_⟩
  by_contra! high
  have cap := (grows.id_le (record t+1)).trans high
  have large := Nat.le_findGreatest (P:=fun n=>base n≤t) cap high
  change record t+1≤record t at large
  omega

private theorem label (n i : Nat) (small : i<width n) : record (base n+i)=n := by
  have bounds := bracket (base n+i)
  rcases lt_trichotomy (record (base n+i)) n with l|e|g
  · have q : base (record (base n+i)+1)≤base n := grows.monotone (Nat.succ_le_of_lt l)
    omega
  · exact e
  · have q := grows.monotone (Nat.succ_le_of_lt g)
    change base n+width n ≤ _ at q
    omega

private theorem read_flag (n i : Nat) (small : i<width n) :
    flag (base n+i)=decide (i=0) := by simp [flag,label n i small]

private theorem read_digit (n i : Nat) (small : i<width n) :
    digit (base n+i)=(n+1).testBit i := by simp [digit,label n i small]

private theorem monotone_width : Monotone width := by
  intro n m le
  apply Nat.succ_le_succ
  apply (Nat.le_log2 (by omega : m+1≠0)).mpr
  exact (Nat.log2_self_le (by omega : n+1≠0)).trans (by omega)

/-- Equal simultaneous windows on the two tracks always have logarithmic
length in the later start b. This holds even when the copies overlap. -/
theorem tracks {a b H : Nat} (order : a<b)
    (marks : ∀i<H,flag (a+i)=flag (b+i))
    (bits : ∀i<H,digit (a+i)=digit (b+i)) : H≤2*((b+2).log2+1) := by
  by_contra! long
  let n := record b+1
  let d := base n-b
  let m := record (a+d)
  have bounds := bracket b
  have bstart : b+d=base n := by dsimp [d,n]; omega
  have dmax : d≤width (record b) := by
    change base (record b)+width (record b)-b≤width (record b)
    omega
  have rle := (grows.id_le (record b)).trans bounds.1
  have lmax : width n≤(b+2).log2+1 := by
    exact monotone_width (Nat.succ_le_succ rle)
  have maxd : d≤(b+2).log2+1 := (dmax.trans (monotone_width (Nat.le_succ _))).trans lmax
  have tag := marks d (by omega)
  rw [bstart] at tag
  have flag_n : flag (base n)=true := by
    simpa using read_flag n 0 (by simp [width])
  rw [flag_n] at tag
  have astart : a+d=base m := of_decide_eq_true tag
  have smaller : m<n := by
    by_contra! ge
    have := grows.monotone ge
    omega
  have lens : width m=width n := by
    have le := monotone_width smaller.le
    by_contra! ne
    have eq := marks (d+width m) (by omega)
    rw [←Nat.add_assoc,astart,←Nat.add_assoc,bstart,show base m+width m=base (m+1) by rfl,
      read_flag n (width m) (by omega)] at eq
    have marker : flag (base (m+1))=true := by simpa using read_flag (m+1) 0 (by simp [width])
    have pos : width m≠0 := by simp [width]
    simp [marker,pos] at eq
  have code : m+1=n+1 := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases inside : i<width n
    · have eq := bits (d+i) (by omega)
      rw [←Nat.add_assoc,astart,←Nat.add_assoc,bstart,read_digit m i (by omega),read_digit n i inside] at eq
      exact eq
    · have hi : 2^(width n)≤2^i := Nat.pow_le_pow_right (by decide) (by omega)
      have h := (@Nat.lt_log2_self (n+1)).trans_le hi
      exact (Nat.testBit_eq_false_of_lt (lt_trans (by omega : m+1<n+1) h)).trans
        (Nat.testBit_eq_false_of_lt h).symm
  omega

/-- The white phases 0 and 3 are separated by two and three black ticks. -/
def clock (t : Nat) := decide (t%7≠0 ∧ t%7≠3)
def right (t : Nat) :=
  if t%7=0 ∨ t%7=1 then flag (t/7) else
  if t%7=3 ∨ t%7=4 then digit (t/7) else false
def mask (t : Nat) := clock t || right t

/-- The center and right-neighbor equations hold at every tick in this
driven four-column strip. The unconstrained outside columns are explicit.
This asserts no evolution law for either of the two outer columns. -/
theorem strip : (∀ t,clock (t+7)=clock t) ∧ clock 0=false ∧ clock 1=true ∧
    ∃ l e : Nat→Bool,∀ t,
    Ruliology.CellularAutomata.Rule30Jen.rule (l t) (clock t) (right t)=clock (t+1) ∧
    Ruliology.CellularAutomata.Rule30Jen.rule (clock t) (right t) (e t)=right (t+1) := by
  refine ⟨fun t=>by simp [clock], rfl,rfl,
    fun t=>xor (clock (t+1)) (mask t),
    fun t=>if clock t then !(right (t+1)) else false,?_⟩
  intro t
  constructor
  · simp [Ruliology.CellularAutomata.Rule30Jen.rule,mask]
  · by_cases white : t%7=0 ∨ t%7=3
    · rcases white with q|q
      · simp [clock,right,q,show (t+1)%7=1 by omega,show (t+1)/7=t/7 by omega,
          Ruliology.CellularAutomata.Rule30Jen.rule]
      · simp [clock,right,q,show (t+1)%7=4 by omega,show (t+1)/7=t/7 by omega,
          Ruliology.CellularAutomata.Rule30Jen.rule]
    · have on : clock t=true := by simp [clock,show t%7≠0 by omega,show t%7≠3 by omega]
      change Ruliology.CellularAutomata.Rule30Jen.rule (clock t) (right t)
        (if clock t then !(right (t+1)) else false)=right (t+1)
      simp only [on,ite_true,Ruliology.CellularAutomata.Rule30Jen.rule,Bool.true_xor]
      by_cases after_ : t%7=1 ∨ t%7=4
      · rcases after_ with q|q
        · simp [right,show (t+1)%7=2 by omega]
        · simp [right,show (t+1)%7=5 by omega]
      · have off : right t=false := by
          simp [right,show t%7≠0 by omega,show t%7≠1 by omega,
            show t%7≠3 by omega,show t%7≠4 by omega]
        simp [off]

private theorem read0 (i : Nat) : mask (7*i)=flag i := by simp [mask,clock,right]
private theorem read3 (i : Nat) : mask (7*i+3)=digit i := by
  simp [mask,clock,right,show (7*i+3)/7=i by omega]

/-- At arbitrary same-phase starts all effective-mask repetitions have at
most logarithmic length. Only the center's masked neighbor is observed. -/
theorem ceiling {a b H : Nat} (lt : a<b) (phase : a%7=b%7)
    (coincides : ∀i<H,mask (a+i)=mask (b+i)) : H≤14*((b+3).log2+1)+12 := by
  let s := (7-b%7)%7
  let A := (a+s)/7
  let B := (b+s)/7
  let L := (H-s)/7
  have sm : s≤6 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have ar : a+s=7*A := by dsimp only [s,A]; omega
  have br : b+s=7*B := by dsimp only [s,B]; omega
  have lift (i : Nat) (room : i<L) (j : Nat) (short : j≤3) :
      mask (7*(A+i)+j)=mask (7*(B+i)+j) := by
    have fits : s+7*i+j<H := by dsimp [L] at room; omega
    have h := coincides _ fits
    rw [show a+(s+7*i+j)=7*(A+i)+j by omega,
      show b+(s+7*i+j)=7*(B+i)+j by omega] at h
    exact h
  have length := tracks (a:=A) (b:=B) (H:=L) (by omega)
    (fun i h=>by simpa only [Nat.add_zero,read0] using lift i h 0 (by decide))
    (fun i h=>by simpa only [read3] using lift i h 3 le_rfl)
  have logle : (B+2).log2≤(b+3).log2 := by
    apply (Nat.le_log2 (by omega : b+3≠0)).mpr
    exact (Nat.log2_self_le (by omega : B+2≠0)).trans (by omega)
  dsimp [L] at length
  omega

/-- An explicit onset after which no repeat reaches three fifths of its
later base age, even with the two-tick allowance in the physical test. -/
theorem below_three_fifths {a b H : Nat} (late : 256≤b)
    (lt : a<b) (phase : a%7=b%7) (coincides : ∀i<H,mask (a+i)=mask (b+i)) :
    5*H+2<3*b := by
  have cap := ceiling lt phase coincides
  let k := (b+3).log2
  have start : 8≤k := (Nat.le_log2 (by omega : b+3≠0)).mpr (by norm_num; omega)
  have exp (n : Nat) : 32*(n+8)≤2^(n+8) := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [show n+1+8=(n+8)+1 by omega,pow_succ]
      omega
  have greater := exp (k-8)
  rw [show k-8+8=k by omega] at greater
  have less : 2^k≤b+3 := Nat.log2_self_le (by omega : b+3≠0)
  change H≤14*(k+1)+12 at cap
  omega

/-- The logarithmic ceiling precludes an eventually periodic mask of any
lag, including lags which do not preserve the phase of the chosen clock. -/
theorem nonperiodic : ¬Ruliology.CellularAutomata.Rule30Jen.EventuallyPeriodic mask := by
  rintro ⟨N,P,pos,per⟩
  have rep (t n : Nat) (late : N≤t) : mask (t+n*P)=mask t := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul,←Nat.add_assoc,per (t+n*P) (by omega),ih]
  let b := N+7*P
  let H := 14*((b+3).log2+1)+13
  have upper := ceiling (a:=N) (b:=b) (H:=H) (by dsimp [b]; omega)
    (by dsimp [b]; omega) (fun i _=>by
      have r:=rep (N+i) 7 (by omega)
      dsimp [b]
      exact (show mask (N+i+7*P)=mask (N+7*P+i) by congr 1; omega) ▸ r.symm)
  dsimp [H] at upper
  omega

end Rule30Submission.NumeralMask
