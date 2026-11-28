import R012

namespace Rule30Submission.Separation
open Ruliology.CellularAutomata Rule30Jen Rule30Window
open Rule30Submission.Eliminate

-- Pack each trial input in the same coordinate chart as the official rows.
def nextWord (y o w : Nat) :=
  (w <<< 1) ^^^ ((w ^^^ (w &&& (y >>> 1))) ^^^ ((w >>> 1) ^^^ ((w >>> 1) &&& o)))

def word (K A B u : Nat) : Nat → Nat
  | 0 => 2^u
  | n+1 => nextWord (row K (A+n)) (row K (B+n)) (word K A B u n)

private theorem boolmix (y o l m r : Bool) :
    xor l (xor (xor m (m && y)) (xor r (r && o)))=mix (!y) (!o) l m r := by
  revert y o l m r; decide +kernel

theorem word_sound (K A B u n k : Nat) (early : A+n≤K) (late : B+n≤K) (inside : n≤k) :
    (word K A B u n).testBit k =
    run (mid A) (right B) (pulse ((u:Int)-K)) n ((k:Int)-K) := by
  induction n generalizing k with
  | zero =>
    simp only [word,run,pulse,Nat.testBit_two_pow]
    congr 1; apply propext; omega
  | succ n ih =>
    have nk : 1≤k := by omega
    simp only [word,nextWord,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftRight,
      Nat.testBit_shiftLeft,decide_eq_true nk,Bool.true_and, boolmix]
    rw [ih (k-1) (by omega) (by omega) (by omega),ih k (by omega) (by omega) (by omega),
      ih (1+k) (by omega) (by omega) (by omega)]
    rw [row_testBit _ _ (by omega : A+n≤K), row_testBit _ _ (by omega : B+n≤K)]
    simp only [run,mid,right]
    rw [show ((k-1:Nat):Int)-K=(k:Int)-K-1 by omega,
      show ((1+k:Nat):Int)-K=(k:Int)-K+1 by omega]

def response (A B : Nat) (taps : List Nat) (x : Int) :=
  parity (fun t => run (mid A) (right B) (pulse x) t 0) taps

def packedResponse (K A B u : Nat) (taps : List Nat) :=
  parity (fun t => (word K A B u t).testBit K) taps

theorem read_response (K A B u : Nat) (taps : List Nat)
    (ages : ∀ t∈taps, A+t≤K ∧ B+t≤K) :
    packedResponse K A B u taps=response A B taps ((u:Int)-K) := by
  unfold packedResponse response
  induction taps with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨ha,hb⟩ := ages t (by simp)
    simp only [parity]
    rw [word_sound _ _ _ _ _ _ ha hb (by omega),Int.sub_self,ih (fun s hs => ages s (by simp [hs]))]

def firstTaps := [5,7,8,9,10,16]
def secondTaps := [2,3,4,7,9,10,13,14,15,16,17,18]

theorem first_certificate (x : Int) (lo : -9≤x) (hi : x≤9) :
    response 3 9 firstTaps x=decide (x=(-9)) := by
  have block : ∀ k : Fin 19, packedResponse 64 3 9 (55+k.val) firstTaps=decide (k.val=0) := by
    decide +kernel
  let k : Fin 19 := ⟨(x+9).toNat,by omega⟩
  have h := block k
  rw [read_response] at h
  · have eq : ((55+k.val:Nat):Int)-((64:Nat):Int)=x := by dsimp [k]; omega
    rw [eq] at h
    apply h.trans
    apply decide_eq_decide.mpr
    dsimp [k]; omega
  · intro t ht; simp [firstTaps] at ht; omega

theorem second_certificate (x : Int) (lo : -17≤x) (hi : x≤17) :
    response 5 17 secondTaps x=decide (x=(-17)) := by
  have block : ∀ k : Fin 35, packedResponse 64 5 17 (47+k.val) secondTaps=decide (k.val=0) := by
    decide +kernel
  let k : Fin 35 := ⟨(x+17).toNat,by omega⟩
  have h := block k
  rw [read_response] at h
  · have eq : ((47+k.val:Nat):Int)-((64:Nat):Int)=x := by dsimp [k]; omega
    rw [eq] at h
    apply h.trans
    apply decide_eq_decide.mpr
    dsimp [k]; omega
  · intro t ht; simp [secondTaps] at ht; omega


def trials (K : Nat) (indices : List Nat) : Field :=
  fun p => parity (fun (u : Nat) => pulse ((u:Int)-K) p) indices

private theorem trials_run (K A B t : Nat) (indices : List Nat) (early : A+t≤K) (late : B+t≤K) :
    run (mid A) (right B) (trials K indices) t 0=
      parity (fun u => (word K A B u t).testBit K) indices := by
  have H := superpose (mid A) (right B) (indices.map fun (u : Nat) => (u:Int)-K) t 0
  have pm (f : Int → Bool) (s : List Nat) :
      parity f (s.map fun (u : Nat) => (u:Int)-K)=parity (fun (u : Nat) => f ((u:Int)-K)) s := by
    induction s with
    | nil => rfl
    | cons u us ih => exact congrArg (xor (f ((u:Int)-K))) ih
  simp only [pm] at H
  rw [show trials K indices=(fun q => parity (fun (u : Nat) => pulse ((u:Int)-K) q) indices) from rfl,H]
  have bits (u : Nat) : run (mid A) (right B) (pulse ((u:Int)-K)) t 0=
      (word K A B u t).testBit K := by
    simpa only [Int.sub_self] using (word_sound K A B u t K early late (by omega)).symm
  exact congrArg (fun g : Nat → Bool => parity g indices) (funext bits)

theorem first_kernel (t : Nat) (ht : t<16) :
    run (mid 3) (right 9) (trials 64 [55,59,60,62,66,71]) t 0=false := by
  rw [trials_run _ _ _ _ _ (by omega) (by omega)]
  have tab : ∀ k : Fin 16, parity (fun u => (word 64 3 9 u k.val).testBit 64)
      [55,59,60,62,66,71]=false := by decide +kernel
  exact tab ⟨t,ht⟩

theorem second_kernel (t : Nat) (ht : t<18) :
    run (mid 5) (right 17) (trials 64 [47,48,70]) t 0=false := by
  rw [trials_run _ _ _ _ _ (by omega) (by omega)]
  have tab : ∀ k : Fin 18, parity (fun u => (word 64 5 17 u k.val).testBit 64)
      [47,48,70]=false := by decide +kernel
  exact tab ⟨t,ht⟩

theorem trial_edges :
    trials 64 [55,59,60,62,66,71] (-9)=true ∧ trials 64 [47,48,70] (-17)=true := by decide +kernel

theorem singleton_readouts :
    selected 3 9 firstTaps=true ∧ selected 5 17 secondTaps=true := by
  have bit (a : Nat) : cell a 0=(row a a).testBit a := by
    simpa using (row_testBit a a le_rfl a).symm
  simp only [selected,bit]
  decide +kernel


-- Separate the center's feedback from the two sides for every observation age.
def stepAt (c r : Gate) (t : Nat) (f : Field) (p : Int) :=
  mix (c t p) (r t p) (f (p-1)) (f p) (f (p+1))

def driven (c r : Gate) (z : Field) (y : Nat → Bool) : Nat → Field
  | 0 => fun p => if p=0 then y 0 else z p
  | t+1 => fun p => if p=0 then y (t+1) else stepAt c r t (driven c r z y t) p

abbrev zeroRow : Field := fun _ => false
abbrev zeroTrace : Nat → Bool := fun _ => false
def trace (c r : Gate) (z : Field) (t : Nat) := run c r z t 0

private theorem mix_linear (c r l m n L M N : Bool) :
    mix c r (xor l L) (xor m M) (xor n N)=xor (mix c r l m n) (mix c r L M N) := by
  revert c r l m n L M N; decide +kernel

theorem split_run (c r : Gate) (z : Field) (t : Nat) (p : Int) :
    run c r z t p=xor (driven c r z zeroTrace t p)
      (driven c r zeroRow (trace c r z) t p) := by
  induction t generalizing p with
  | zero => by_cases h : p=0 <;> simp [driven,zeroRow,zeroTrace,trace,run,h]
  | succ t ih =>
    by_cases h : p=0
    · subst p; simp [driven,zeroTrace,trace]
    · simp only [run,driven,ite_eq_right h,stepAt,ih,mix_linear]

def innovation (c r : Gate) (y : Nat → Bool) (t : Nat) :=
  xor (y (t+1)) (stepAt c r t (driven c r zeroRow y t) 0)

theorem innovation_row (c r : Gate) (z : Field) (t : Nat) :
    innovation c r (trace c r z) t=stepAt c r t (driven c r z zeroTrace t) 0 := by
  unfold innovation
  change xor (mix _ _ (run c r z t _) (run c r z t _) (run c r z t _)) _=_
  rw [split_run c r z t (0-1),split_run c r z t 0,split_run c r z t (0+1),mix_linear]
  simp [stepAt]

def eastern (z : Field) := ∀ p≤0, z p=false

theorem cut_support (c r : Gate) (z : Field) (east : eastern z) (t : Nat) :
    ∀ p≤0, driven c r z zeroTrace t p=false := by
  induction t with
  | zero => intro p hp; simp [driven,zeroTrace,east p hp]
  | succ t ih =>
    intro p hp; by_cases e : p=0
    · simp [driven,e,zeroTrace]
    · simp [driven,e,stepAt,ih (p-1) (by omega),ih p hp,ih (p+1) (by omega),mix]

theorem east_read (c r : Gate) (z : Field) (east : eastern z) (t : Nat) :
    innovation c r (trace c r z) t=(r t 0 && driven c r z zeroTrace t 1) := by
  rw [innovation_row]; simp [stepAt,mix,cut_support c r z east t (-1) (by decide),
    cut_support c r z east t 0 le_rfl]

-- Gain on the carried value at site one and possible injection from site two.
def gain (c : Gate) (s : Nat) : Nat → Bool
  | 0 => true
  | k+1 => c (s+k) 1 && gain c s k

def leakage (c r : Gate) (s : Nat) : Nat → Bool
  | 0 => false
  | k+1 => r (s+k) 1 || (c (s+k) 1 && leakage c r s k)

theorem port_gain (c r : Gate) (z : Field) (east : eastern z) (s k : Nat)
    (quiet : leakage c r s k=false) :
    driven c r z zeroTrace (s+k) 1 = (gain c s k && driven c r z zeroTrace s 1) := by
  induction k with
  | zero => simp [gain]
  | succ k ih =>
    have hz := cut_support c r z east (s+k) 0 le_rfl
    cases b : c (s+k) 1 <;> cases a : r (s+k) 1 <;>
      simp [leakage,a,b] at quiet <;>
      simp [driven,stepAt,mix,gain,a,b,hz]
    exact ih quiet

-- A row combination with coefficient one at its latest reading (k>0).
-- It annihilates EVERY eastern input, including arbitrary counterfactual ones.
theorem east_cancel (c r : Gate) (z : Field) (east : eastern z) (s k : Nat)
    (startOpen : r s 0=true) (endOpen : r (s+k) 0=true)
    (quiet : leakage c r s k=false) :
    xor (innovation c r (trace c r z) (s+k))
      (gain c s k && innovation c r (trace c r z) s)=false := by
  rw [east_read c r z east (s+k),east_read c r z east s,endOpen,startOpen]
  simp [port_gain c r z east s k quiet]

-- Actual Rule 30 holds the right neighbor black through a white-center run.
theorem white_run (A B s k : Nat) (white : ∀ n≤k, cell (B+(s+n)) 0=false)
    (black : cell (B+s) 1=true) :
    leakage (mid A) (right B) s k=false ∧ cell (B+(s+k)) 1=true := by
  induction k with
  | zero => simp [leakage,black]
  | succ k ih =>
    obtain ⟨h,b⟩ := ih (fun n hn => white n (by omega))
    constructor
    · simp [leakage,right,b,h]
    · have w := white k (by omega)
      change rule (cell (B+(s+k)) 0) (cell (B+(s+k)) 1) (cell (B+(s+k)) 2)=true
      simp [rule,w,b]

open Rule30Diagonals

-- The oldest eastern pulse loses its fastest ray but gets a second ray.
-- Once the first ray is zero, that second ray has only one live predecessor.
theorem delayed_step (c r : Gate) (x : Int) (gate : r 0 (x-1)=false) (k : Nat) :
    run c r (pulse x) (k+2) (x-(k+1:Nat)) =
      (r (k+1) (x-(k+1:Nat)) && run c r (pulse x) (k+1) (x-k)) := by
  let p := x-((k+1:Nat):Int)
  change mix (c (k+1) p) (r (k+1) p) _ _ _=_
  rw [cone c r x (k+1) (p-1) (Or.inr (by dsimp [p]; omega))]
  have h : run c r (pulse x) (k+1) p=false := east_block c r x gate k
  rw [h,show p+1=x-k by dsimp [p]; omega]
  simp [mix,p]

private theorem clock_return (h j t : Nat) (hj : h≤j) : R h (2^j+t)=R h t := by
  have iter (m : Nat) : R h (t+m*2^h)=R h t := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.succ_mul,←Nat.add_assoc,R_periodic,ih]
  rw [show j=h+(j-h) by omega,Nat.pow_add,Nat.add_comm,Nat.mul_comm]
  exact iter _

private theorem first_closed (j : Nat) (hj : 1≤j) :
    right (2^j+1) 0 (((2^j+1:Nat):Int)-1)=false := by
  have h := clock_return 1 j 1 hj
  have b : R 1 1=true := by decide
  simpa [right,R] using congrArg Bool.not (h.trans b)

theorem delayed_gate (j k : Nat) (hj : 2*(k+1)≤j) :
    right (2^j+1) (k+1) (((2^j+1:Nat):Int)-(k+1:Nat))=true := by
  have w : D 2 (k+2)=false := by
    have e := D_step 0 (k+1)
    rw [D_zero,D_one] at e
    exact e
  have h := clock_return (2*(k+1)) j (k+2) hj
  unfold R at h
  have e : ((k+2:Nat):Int)-(2*(k+1):Nat)=2-((k+2:Nat):Int) := by omega
  have e' : ((2^j+(k+2):Nat):Int)-(2*(k+1):Nat)=((2^j+1:Nat):Int)-(k+1:Nat) := by omega
  rw [e,e'] at h
  change cell (k+2) (2-((k+2:Nat):Int))=false at w
  unfold right
  rw [show 2^j+1+(k+1)=2^j+(k+2) by omega,h,w]; rfl

theorem delayed_survival (A j k : Nat) (young : A<2^j+1) (hj : 1≤j) (clock : 2*k≤j) :
    run (mid A) (right (2^j+1)) (pulse ((2^j+1:Nat):Int)) (k+1)
      (((2^j+1:Nat):Int)-k)=true := by
  let B : Nat := 2^j+1
  induction k with
  | zero =>
    change run (mid A) (right B) (pulse (B:Int)) 1 ((B:Int)-(0:Nat))=true
    have ab : A<B := young
    have w := Rule30Diagonals.cell_eq_false_of_gt A ((B:Int)+1) (by omega)
    simp [run,pulse,mid,mix,w,show (B:Int)-1≠B by omega,show (B:Int)+1≠B by omega]
  | succ k ih =>
    rw [delayed_step _ _ _ (first_closed j hj),delayed_gate j k clock,ih (by omega)]
    rfl


-- The exact coefficient at the center on its first possible arrival after B.
def diagProduct (B : Nat) : Nat → Bool
  | 0 => true
  | k+1 => (!(D (2*B) (B+(k+1)))) && diagProduct B k

theorem delayed_product (A j k : Nat) (young : A<2^j+1) (hj : 1≤j) :
    let B := 2^j+1
    run (mid A) (right B) (pulse (B:Int)) (k+1) ((B:Int)-k)=diagProduct B k := by
  let B : Nat := 2^j+1
  change run (mid A) (right B) (pulse (B:Int)) (k+1) ((B:Int)-k)=diagProduct B k
  induction k with
  | zero => exact delayed_survival A j 0 young hj (by omega)
  | succ k ih =>
    rw [delayed_step _ _ _ (first_closed j hj),ih,diagProduct]
    have eq : (B:Int)-(k+1:Nat)=((2*B:Nat):Int)-(B+(k+1):Nat) := by omega
    change ((!cell (B+(k+1)) ((B:Int)-(k+1:Nat))) && diagProduct B k)=_
    rw [eq]; rfl

theorem first_post_edge (A j : Nat) (young : A<2^j+1) (hj : 1≤j) :
    let B := 2^j+1
    run (mid A) (right B) (pulse (B:Int)) (B+1) 0=diagProduct B B := by
  simpa only [Int.sub_self] using delayed_product A j (2^j+1) young hj

theorem driven_add (c r : Gate) (u v : Nat → Bool) (t : Nat) (p : Int) :
    driven c r zeroRow (fun s => xor (u s) (v s)) t p =
      xor (driven c r zeroRow u t p) (driven c r zeroRow v t p) := by
  induction t generalizing p with
  | zero => by_cases e : p=0 <;> simp [driven,zeroRow,e]
  | succ t ih =>
    by_cases e : p=0 <;> simp [driven,stepAt,e,ih,mix_linear]

theorem driven_prefix (c r : Gate) (u v : Nat → Bool) (t : Nat)
    (same : ∀ s≤t, u s=v s) (p : Int) :
    driven c r zeroRow u t p = driven c r zeroRow v t p := by
  induction t generalizing p with
  | zero => simp [driven,same 0 le_rfl]
  | succ t ih =>
    simp [driven,stepAt,same _ le_rfl,ih (fun s hs => same s (by omega))]

end Rule30Submission.Separation
