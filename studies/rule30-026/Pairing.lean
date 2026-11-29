import Diamond
namespace Rule30Submission.Pairing
open Ruliology.CellularAutomata Rule30Jen Rule30Diagonals
open Rule30Submission.SourceMemory Rule30Submission.Diamond

def radial (j t : Nat) := if j=0 then Q t 0 else xor (Q t (-(j:Int))) (Q t (j:Int))

def wave (v : Nat → Nat → Bool) : Nat → Nat → Bool
  | 0,_ => false
  | 1,t => v 0 t
  | d+2,t => xor (xor (xor (wave v (d+1) (t+1)) (wave v (d+1) t)) (wave v d t)) (v (d+1) t)

private theorem source_wave (d t : Nat) : bonds d t 0=wave radial d t := by
  induction d using Nat.twoStepInduction generalizing t with
  | zero => rfl
  | one => simp [bonds,wave,radial]
  | more d ih jh => simp [bonds,wave,radial,ih,jh]

private theorem causal {v w : Nat → Nat → Bool} (d t s : Nat)
    (eqn : ∀ j u, j+u<d → v j (t+u)=w j (s+u)) :
    wave v d t=wave w d s := by
  induction d using Nat.twoStepInduction generalizing t s with
  | zero => rfl
  | one => exact eqn 0 0 (by decide)
  | more d ih jh =>
    simp only [wave]
    rw [jh (t+1) (s+1) (by intro j u h; simpa only [Nat.add_assoc] using eqn j (1+u) (by omega)),
      jh t s (fun j u h => eqn _ _ (by omega)),ih t s (fun j u h => eqn _ _ (by omega)),
      show v (d+1) t=w (d+1) s from eqn (d+1) 0 (by omega)]

def interior (R : Nat) (j t : Nat) := if j<R then radial j t else false
def exterior (R : Nat) (j t : Nat) := if R≤j then radial j t else false

private theorem add_wave (v w : Nat → Nat → Bool) (D t : Nat) :
    wave (fun j t => xor (v j t) (w j t)) D t=xor (wave v D t) (wave w D t) := by
  induction D using Nat.twoStepInduction generalizing t with
  | zero => rfl
  | one => rfl
  | more d ih jh =>
    simp only [wave,jh,ih]
    exact (by decide : ∀ a b c d e f g h : Bool,
      xor (xor (xor (xor a b) (xor c d)) (xor e f)) (xor g h) =
      xor (xor (xor (xor a c) e) g) (xor (xor (xor b d) f) h)) _ _ _ _ _ _ _ _

private theorem below (R d t : Nat) (h : d≤R) : wave (exterior R) d t=false := by
  induction d using Nat.twoStepInduction generalizing t with
  | zero => rfl
  | one => simp [wave,exterior,show ¬R≤0 by omega]
  | more d ih jh => simp [wave,exterior,jh _ (by omega),ih _ (by omega),show ¬R≤d+1 by omega]

private theorem shift (R w t : Nat) (pos : 0<R) :
    wave (exterior R) (R+w) t=wave (fun j => radial (R+j)) w t := by
  induction w using Nat.twoStepInduction generalizing t with
  | zero => simpa [wave] using below R R t le_rfl
  | one =>
    obtain ⟨k,rfl⟩ : ∃ k, R=k+1 := ⟨R-1,by omega⟩
    simp only [wave,below _ _ _ (by omega : k+1≤k+1),below _ _ _ (by omega : k≤k+1),
      exterior,ite_eq_left (by omega : k+1≤k+1),Bool.false_xor,Nat.add_zero]
  | more w ih jh =>
    rw [show R+(w+2)=(R+w)+2 by omega,wave,wave]
    simp only [show R+w+1=R+(w+1) by omega,jh,ih,exterior,ite_eq_left (by omega : R≤R+(w+1))]

theorem split (R w t : Nat) (pos : 0<R) :
    bonds (R+w) t 0=xor (wave (interior R) (R+w) t) (wave (fun j => radial (R+j)) w t) := by
  have cut : radial=fun j t => xor (interior R j t) (exterior R j t) := by
    funext j t; by_cases h : j<R
    · simp [interior,exterior,h,show ¬R≤j by omega]
    · simp [interior,exterior,h,show R≤j by omega]
  rw [source_wave,←shift R w t pos,←add_wave]
  exact congrArg (fun v => wave v (R+w) t) cut

private theorem repeatP {f : Nat → Bool} {T p : Nat} (per : ∀ t≥T,f (t+p)=f t)
    (t l : Nat) (late : T≤t) : f (t+p*l)=f t := by
  induction l with
  | zero => simp
  | succ l ih => rw [Nat.mul_succ,←Nat.add_assoc,per _ (by omega),ih]

private theorem clocks (L : Nat) : ∃ T,∀ j≤L,∀ t≥T,∀ l,
    D j (t+2^L*l)=D j t ∧ R j (t+2^L*l)=R j t := by
  have thresholds (N : Nat) : ∃ T, ∀ j≤N,∀ t≥T,D j (t+2^j)=D j t := by
    induction N with
    | zero => obtain ⟨T,h⟩ := D_periodic 0; exact ⟨T,fun j hj => by simpa [show j=0 by omega] using h⟩
    | succ n ih =>
      obtain ⟨A,ha⟩ := ih; obtain ⟨B,hb⟩ := D_periodic (n+1)
      refine ⟨max A B,?_⟩; intro j hj t ht
      by_cases e : j=n+1
      · subst j; exact hb t (by omega)
      · exact ha j (by omega) t (by omega)
  obtain ⟨T,ht⟩ := thresholds L
  refine ⟨T,?_⟩; intro j h t late l
  have k : 2^L*l=2^j*(2^(L-j)*l) := by
    rw [←Nat.mul_assoc,←Nat.pow_add,show j+(L-j)=L by omega]
  rw [k]
  exact ⟨repeatP (ht j h) t _ late,repeatP (fun t _ => R_periodic j t) t _ (Nat.zero_le t)⟩

-- Compare at radii R+j and R+s+j for widths R+w and R+s+w; all temporal offsets inside the shell are included.
theorem match_inputs (w : Nat) : ∃ T, ∀ R≥T,∀ l j u, j+u<w →
    let s := 2^(20+2*w)*l
    Q (18+(R+s+w)+u) (-((R+s+j:Nat):Int)) = Q (18+(R+w)+u) (-((R+j:Nat):Int)) ∧
    Q (18+(R+s+w)+u) ((R+s+j:Nat):Int) = Q (18+(R+w)+u) ((R+j:Nat):Int) := by
  obtain ⟨T,cl⟩ := clocks (20+2*w)
  refine ⟨T,?_⟩
  intro R h l j u cu
  let s := 2^(20+2*w)*l
  let a := 18+(R+w)+u
  let z := 18+w+u-j
  change Q (18+(R+s+w)+u) _ = Q a _ ∧ Q (18+(R+s+w)+u) _ = Q a _
  have shiftA : 18+(R+s+w)+u=a+s := by dsimp [a]; omega
  rw [shiftA]
  have left (j : Nat) (age : Nat) (x : Int) (eqn : (j:Int)-age=x) : cell age x=D j age := by simp [D,eqn]
  have right (j : Nat) (age : Nat) (x : Int) (eqn : (age:Int)-j=x) : cell age x=Rule30Diagonals.R j age := by simp [Rule30Diagonals.R,eqn]
  constructor
  · simp only [Q]
    rw [left z (a+s) _ (by dsimp [z,a,s]; omega),left (z+1) (a+s) _ (by dsimp [z,a,s]; omega),
      left z a _ (by dsimp [z,a,s]; omega),left (z+1) a _ (by dsimp [z,a,s]; omega),
      (cl z (by dsimp [z]; omega) a (by dsimp [a]; omega) l).1,
      (cl (z+1) (by dsimp [z]; omega) a (by dsimp [a]; omega) l).1]
  · simp only [Q]
    rw [right z (a+s) _ (by dsimp [z,a,s]; omega),right (z-1) (a+s) _ (by dsimp [z,a,s]; omega),
      right z a _ (by dsimp [z,a,s]; omega),right (z-1) a _ (by dsimp [z,a,s]; omega),
      (cl z (by dsimp [z]; omega) a (by dsimp [a]; omega) l).2,
      (cl (z-1) (by dsimp [z]; omega) a (by dsimp [a]; omega) l).2]


theorem interior_difference (w : Nat) : ∃ T, ∀ R≥T,∀ l,
    let s := 2^(20+2*w)*l
    xor (bonds (R+s+w) (18+(R+s+w)) 0) (bonds (R+w) (18+(R+w)) 0) =
      xor (wave (interior (R+s)) (R+s+w) (18+(R+s+w))) (wave (interior R) (R+w) (18+(R+w))) := by
  obtain ⟨T,raw⟩ := match_inputs w
  refine ⟨T+1,?_⟩; intro R h l
  let s := 2^(20+2*w)*l
  have tails : wave (fun j => radial (R+s+j)) w (18+(R+s+w)) =
      wave (fun j => radial (R+j)) w (18+(R+w)) := by
    apply causal
    intro j u hj
    obtain ⟨a,b⟩ := raw R (by omega) l j u hj
    simp only [radial,ite_eq_right (by omega : R+s+j≠0),ite_eq_right (by omega : R+j≠0)]
    rw [a,b]
  dsimp only
  rw [split (R+s) w _ (by omega),split R w _ (by omega),tails]
  exact (by decide : ∀ a b c : Bool, xor (xor a c) (xor b c)=xor a b) _ _ _

end Rule30Submission.Pairing
