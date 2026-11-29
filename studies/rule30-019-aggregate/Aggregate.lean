import R019

namespace Rule30Submission.Aggregate
open Ruliology.CellularAutomata Rule30Jen
open Rule30Submission.SourceMemory Rule30Submission.Blocks Rule30Submission.Filter

def drive (w : Nat → Bool) : Nat → Field
  | 0 => fun _ => false
  | t+1 => add (L (drive w t)) (fun x => w t && point 1 x)

def west (B : Nat) := startAt B (fun t => drive (fun s => Q (B+s) (-1)) t 0)

private theorem join (z : Field) (u t : Nat) : run z (u+t)=run (run z u) t := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg L ih

private theorem next_bound (z : Field) (b : Nat) (h : Bounded z b) : Bounded (L z) (b+1) := by
  intro x hx
  have quiet (y : Int) (e : x-1≤y ∧ y≤x+1) := h y (by rcases hx with hx|hx <;> omega)
  rw [L,quiet _ (by omega),quiet _ (by omega),quiet _ (by omega)]; rfl

private theorem space (w : Nat → Bool) (n : Nat) : Bounded (drive w n) n := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro x hx
    have away : x≠ -((1:Nat):Int) := by rcases hx with hx|hx <;> omega
    simp only [drive,add,next_bound _ n ih x hx,point,decide_eq_false away,Bool.and_false,Bool.xor_self]

private theorem expand (z : Field) (b : Nat) (h : Bounded z b) (t : Nat) :
    Bounded (run z t) (b+t) := by
  induction t with
  | zero => exact h
  | succ t ih => exact next_bound _ _ ih

-- Differencing a periodically driven field leaves its startup packet.
theorem startup (w : Nat → Bool) (P : Nat) (per : ∀ t,w (P+t)=w t) (t : Nat) :
    drive w (P+t)=add (run (drive w P) t) (drive w t) := by
  induction t with
  | zero => funext x; simp [run,drive,add]
  | succ t ih =>
    funext x
    change xor (L (drive w (P+t)) x) (w (P+t) && point 1 x)=_
    rw [ih,per]
    simp [drive,run,L,add,three,Bool.xor_left_comm,Bool.xor_comm]

private theorem central_sample (z : Field) (r k : Nat) (inside : r<2^k)
    (h : Bounded z r) (n : Nat) : readout z (n*2^k)=z 0 := by
  have off (x : Int) (hx : x≠0) : sample (2^k) z x=false := by
    unfold sample
    apply h
    by_cases pos : 0<x
    · right
      have le := Int.mul_le_mul_of_nonneg_left (show 1≤x by omega)
        (show 0≤((2^k:Nat):Int) by omega)
      simp only [Int.mul_one] at le
      omega
    · left
      have le := Int.mul_le_mul_of_nonneg_left (show x≤ -1 by omega)
        (show 0≤((2^k:Nat):Int) by omega)
      simp only [Int.mul_neg,Int.mul_one] at le
      omega
  have mir : mirror (sample (2^k) z) := by
    intro x; by_cases e : x=0
    · simp [e]
    · rw [off x e,off (-x) (by omega)]
  have v := mirror_center _ mir n
  rw [decimation] at v
  simpa only [readout,sample,Int.mul_zero] using v

theorem periodic_drive_removed (B k P : Nat) (b : 2≤B) (fits : B+P≤2^k+1)
    (w : Nat → Bool) (per : ∀ t,w (P+t)=w t) (n : Nat) :
    extract (2^k) P (startAt B (fun t => drive w t 0)) n=false := by
  let q := 2^k
  let o := q+1-P-B
  let z := run (drive w P) o
  have phase_const (j : Nat) : phase q P (startAt B (fun t => drive w t 0)) j=z 0 := by
    have big : B+P≤q+1 := fits
    have e : (j+1)*q+1-P=B+(o+j*q) := by rw [Nat.succ_mul]; dsimp [o]; omega
    simp only [phase,lag,e,startAt,show B≤B+(o+j*q)+P by omega,
      show B≤B+(o+j*q) by omega,ite_true,Nat.add_sub_cancel_left,
      show B+(o+j*q)+P-B=P+(o+j*q) by omega,startup w P per (o+j*q),add,
      Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
    rw [join (drive w P) o (j*q)]
    exact central_sample z (P+o) k (by change P+o<q; dsimp [o]; omega)
      (expand _ P (space w P) o) j
  change xor (phase q P _ (n+1)) (phase q P _ n)=false
  rw [phase_const,phase_const,Bool.xor_self]

theorem west_removed (B k P : Nat) (b : 2≤B) (fits : B+P≤2^k+1)
    (period : ∀ t≥B,center (t+P)=center t) (n : Nat) :
    extract (2^k) P (west B) n=false := by
  apply periodic_drive_removed B k P b fits
  intro t
  simp only [determined_source,show B+(P+t)=(B+t)+P by omega,
    show B+t+P+1=(B+t+1)+P by omega]
  change (center (B+t+P) && !center (B+t+1+P))=(center (B+t) && !center (B+t+1))
  rw [period _ (by omega),period _ (by omega)]

-- Coarsening offers no additional independent test of a periodic remainder.
def coarsen (y : Nat → Bool) (n : Nat) := xor (y (2*n+1)) (y (2*n+2))

theorem doubled (q P : Nat) (f : Nat → Bool) (n : Nat) :
    extract (2*q) P f n=coarsen (extract q P f) n := by
  have e (t : Nat) : phase (2*q) P f t=phase q P f (2*t+1) := by
    unfold phase
    rw [show (t+1)*(2*q)=(2*t+1+1)*q by ring]
  simp only [extract,lag,coarsen,e,show 2*(n+1)+1=2*n+2+1 by omega,
    show 2*n+1+1=2*n+2 by omega]
  simp [Bool.xor_left_comm,Bool.xor_comm]

theorem periodic_coarsen (y : Nat → Bool) (h : EventuallyPeriodic y) :
    EventuallyPeriodic (coarsen y) := by
  obtain ⟨T,p,hp,per⟩ := h
  refine ⟨T,p,hp,?_⟩
  intro t ht
  simp only [coarsen,show 2*(t+p)+1=2*t+1+p+p by omega,
    show 2*(t+p)+2=2*t+2+p+p by omega,
    per (2*t+1+p) (by omega),per (2*t+2+p) (by omega),
    per (2*t+1) (by omega),per (2*t+2) (by omega)]

def withoutWest (B t : Nat) := add (net B t) (drive (fun s => Q (B+s) (-1)) t)

theorem without_step (B t : Nat) (x : Int) :
    withoutWest B (t+1) x=xor (L (withoutWest B t) x) (if x= -1 then false else Q (B+t) x) := by
  unfold withoutWest
  by_cases h : x= -1
  · subst x
    simp [drive,net,L,three,add,point,Bool.xor_comm,Bool.xor_left_comm]
  · simp only [drive,net,L,three,add,point,Nat.cast_one,decide_eq_false h,
      Bool.and_false,Bool.xor_false,h,ite_false]
    simp [Bool.xor_comm,Bool.xor_left_comm]

def rest (B : Nat) := startAt B (fun t => withoutWest B t 0)

private theorem extract_add (q P : Nat) (f g : Nat → Bool) (n : Nat) :
    extract q P (fun t => xor (f t) (g t)) n=xor (extract q P f n) (extract q P g n) := by
  simp [extract,lag,phase,Bool.xor_left_comm,Bool.xor_comm]

theorem reduced_obligation (b k P n : Nat) (hp : 0<P) (fits : 2*b+1+P≤2^k)
    (period : ∀ t≥2*b+2,center (t+P)=center t) :
    extract (2^k) P (rest (2*b+2)) n=lag 1 g n := by
  let B := 2*b+2
  have e : rest B=fun t => xor (future B t) (west B t) := by
    funext t; by_cases h : B≤t <;> simp [rest,withoutWest,future,west,startAt,h,add]
  change extract _ _ (rest B) n=_
  rw [e,extract_add,west_removed B k P (by dsimp [B]; omega) (by dsimp [B]; omega) period,
    Bool.xor_false]
  apply required_tail b k P B n hp fits period
  have big := Nat.mul_le_mul_right (2^k) (show 1≤n+1 by omega)
  dsimp [B]; omega

def errorBit (q P B : Nat) (n : Nat) := xor (extract q P (future B) n) (lag 1 g n)

private theorem error_center (b k P n : Nat) (hp : 0<P) (fits : 2*b+1+P≤2^k) :
    errorBit (2^k) P (2*b+2) n=extract (2^k) P center n := by
  rw [errorBit,actual_filter b k P n hp fits,Bool.xor_comm]

theorem doubled_error (b d k P n : Nat) (hp : 0<P)
    (first : 2*b+1+P≤2^k) (second : 2*d+1+P≤2^(k+1)) :
    errorBit (2^(k+1)) P (2*d+2) n=coarsen (errorBit (2^k) P (2*b+2)) n := by
  rw [error_center d _ _ _ hp second,Nat.pow_succ,Nat.mul_comm (2^k) 2,doubled]
  simp only [coarsen,error_center b _ _ _ hp first]

end Rule30Submission.Aggregate
