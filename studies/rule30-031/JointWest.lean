import JointTaps

namespace Rule30Submission.JointWest
open Ruliology.CellularAutomata Rule30Jen
open Rule30Submission.Scale Rule30Submission.SourceMemory

/-- One coarse western source column, sampled every two fine ticks.
    The source and readout use the same coarse clock origin. -/
def channel (h : Nat→Bool) (D A : Nat) := response
  (fun t x=>if x= -1 then h (A+2*t) else false) D 0 0

def west (D A : Nat) := response
  (fun t x=>if x= -1 then response Q 2 (A+2*t) (-2) else false) D 0 0

/-- B is the largest included width. Every smaller width has terminal fine
    age A+2B too, so its starting age lies strictly after A. -/
def readout (h : Nat→Bool) (B : Nat) (ds : List Nat) (A : Nat) :=
  xor (channel h B A) ((ds.map (fun D=>channel h D (A+2*(B-D)))).foldr xor false)

theorem first_pulse (B : Nat) (pos : 0<B) (mult : 3∣B) :
    response (NestSlice.pulse 0 (-1)) B 0 0=true := by
  have room : 2≤B := by omega
  have coeff:=NestCoeff.slice 0 (B-2)
  simp only [pow_zero,Nat.sub_self,one_dvd,ite_true,Nat.div_one,
    ite_eq_right (show ¬(B-2+1)%3=0 by omega)] at coeff
  have e:=NestSlice.kernel_read 0 (-1) (B-2) 0
  rw [show (-1:Int).natAbs+1+(B-2)=B by simpa using (by omega : 1+1+(B-2)=B)] at e
  simp only [NestSlice.series,le_refl,ite_true,Nat.sub_self,coeff] at e
  cases val : response (NestSlice.pulse 0 (-1)) B 0 0 <;> simp_all [MovingEval.bit]

private theorem localize (h g : Nat→Bool) (D A : Nat)
    (eqv : ∀ s, s<D → h (A+2*s)=g (A+2*s)) : channel h D A=channel g D A := by
  apply Interior.causal
  intro s y lo hi
  by_cases b : y= -1
  · rw [ite_eq_left b,ite_eq_left b,eqv _ (by omega)]
  · rw [ite_eq_right b,ite_eq_right b]

private theorem list_equal (ds : List Nat) (f g : Nat→Bool) (e : ∀ d∈ds,f d=g d) :
    (ds.map f).foldr xor false=(ds.map g).foldr xor false := by
  rw [List.map_congr_left e]

private theorem head_flip (B : Nat) (pos : 0<B) (mult : 3∣B) (ds : List Nat)
    (smaller : ∀ d∈ds,d<B) (h g : Nat→Bool) (z : h 0=false) (o : g 0=true)
    (tail : ∀ j, 0<j → h j=g j) : readout g B ds 0= !readout h B ds 0 := by
  have split : (fun (t:Nat) (x:Int)=>if x= -1 then g (0+2*t) else false)=
      fun t=>add (fun (x:Int)=>if x= -1 then h (0+2*t) else false) (NestSlice.pulse 0 (-1) t) := by
    funext t x
    by_cases b : x= -1
    · subst x
      by_cases j : t=0
      · simp [j,z,o,add,NestSlice.pulse]
      · simp [add,NestSlice.pulse,j,tail (2*t) (by omega)]
    · simp [b,add,NestSlice.pulse]
  have top : channel g B 0= !channel h B 0 := by
    unfold channel
    rw [split,Region.linear,first_pulse B pos mult,Bool.xor_true]
  have later : ∀ d∈ds, channel g d (0+2*(B-d))=channel h d (0+2*(B-d)) := by
    intro d hd
    have s := smaller d hd
    exact localize _ _ _ _ (fun i _=>(tail _ (by omega)).symm)
  unfold readout
  rw [top,list_equal _ _ _ later]
  exact (by decide : ∀ a b : Bool,xor (!a) b= !xor a b) _ _

private def pack (k : Nat) (b : Bool) (tail : Fin k→Bool) (s : Nat) :=
  if s=0 then b else if hs : s-1<k then tail ⟨s-1,hs⟩ else false

private theorem encoded (h : Nat→Bool) (B : Nat) (ds : List Nat) (smaller : ∀ d∈ds,d<B) (A : Nat) :
    readout h B ds A=readout (pack (2*B) (h A) (fun i=>h (A+1+i.val))) B ds 0 := by
  let g:=pack (2*B) (h A) (fun i=>h (A+1+i.val))
  have eqv (s : Nat) (hs : s≤2*B) : h (A+s)=g s := by
    cases s with
    | zero => simp [g,pack]
    | succ s => simp [g,pack,show s<2*B by omega,show A+(s+1)=A+1+s by omega]
  have block (d n : Nat) (room : n+2*d≤2*B) : channel h d (A+n)=channel g d n := by
    apply Interior.causal
    intro s y lo hi
    by_cases b : y= -1
    · rw [ite_eq_left b,ite_eq_left b,Nat.add_assoc,eqv _ (by omega)]
    · rw [ite_eq_right b,ite_eq_right b]
  have a : channel h B A=channel g B 0 := by simpa only [Nat.add_zero] using block B 0 (by omega)
  have rest : ∀ d∈ds, channel h d (A+2*(B-d))=channel g d (0+2*(B-d)) := by
    intro d hd
    have s:=smaller d hd
    simpa only [Nat.zero_add] using block d (2*(B-d)) (by omega)
  change xor _ _=xor (channel g B 0) _
  rw [a,list_equal _ _ _ rest]

/-- Sampling at step two still preserves the earliest sample as an unmasked
    pivot when the fine time origin A sweeps over *all* consecutive ages. -/
theorem reflects (h : Nat→Bool) (B : Nat) (pos : 0<B) (mult : 3∣B)
    (ds : List Nat) (smaller : ∀ d∈ds,d<B) :
    EventuallyPeriodic (readout h B ds) → EventuallyPeriodic h := by
  let code (b : Bool) (v : Fin (2*B)→Bool) := readout (pack (2*B) b v) B ds 0
  have perm (v : Fin (2*B)→Bool) : Function.Injective (fun b=>code b v) := by
    have f : code true v= !code false v := head_flip B pos mult ds smaller
      _ _ (by simp [pack]) (by simp [pack]) (by intro j hj; simp [pack,show j≠0 by omega])
    have ne : code true v≠code false v := by rw [f]; cases code false v <;> decide
    intro a b eqn
    cases a <;> cases b
    · rfl
    · exact (ne eqn.symm).elim
    · exact (ne eqn).elim
    · rfl
  have clocks : readout h B ds=fun t=>code (h t) (fun i=>h (t+1+i.val)) :=
    funext (encoded h B ds smaller)
  rw [clocks]
  exact JointTaps.earliest (2*B) code h perm

theorem singleton (B : Nat) (pos : 0<B) (mult : 3∣B)
    (ds : List Nat) (smaller : ∀ d∈ds,d<B)
    (per : EventuallyPeriodic (fun t=>cell t 0)) :
    ¬EventuallyPeriodic (fun A=>xor (west B A)
      ((ds.map (fun D=>west D (A+2*(B-D)))).foldr xor false)) := by
  let h:=fun t=>response Q 2 t (-2)
  change ¬EventuallyPeriodic (readout h B ds)
  exact fun lost=> Observer.compressed_nonperiodic 0 per (reflects h B pos mult ds smaller lost)

end Rule30Submission.JointWest
