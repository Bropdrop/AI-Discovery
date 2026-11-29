import CentralFork

namespace Rule30Submission.NoIsolatedFlip
open Ruliology.CellularAutomata Rule30Jen
open Rule30Submission.SourceDecoder Rule30Submission.CentralFork

private structure East where
  one : Bool
  two : Bool
  three : Bool
  deriving DecidableEq

private def adv (c : Bool) (a : East) (d : Bool) : East :=
  ⟨rule c a.one a.two,rule a.one a.two a.three,rule a.two a.three d⟩

private def sample (u : History) (t : Nat) (x : Int) : East :=
  ⟨u t (x+1),u t (x+2),u t (x+3)⟩

private theorem genuine (u : History) (law : Genuine u) (x : Int) (t : Nat) :
    sample u (t+1) x=adv (u t x) (sample u t x) (u t (x+4)) := by
  simp only [sample,adv,law t (x+1),law t (x+2),law t (x+3),add_sub_cancel_right,
    show x+1+1=x+2 by omega,show x+2-1=x+1 by omega,
    show x+2+1=x+3 by omega,show x+3-1=x+2 by omega,show x+3+1=x+4 by omega]

private def code (a : East) := a.one.toNat + 2*a.two.toNat + 4*a.three.toNat
private def index (c : Bool) (a b : East) := 64*c.toNat+8*code a+code b

/-- The order of each of the 128 paired states is stored in a seven-bit
    field. The following three finite lemmas check all uses of this table. -/
private def grade (c : Bool) (a b : East) : Nat :=
  (228763361872799855407131956480202408945934915459833450027038679606823011059628227200261719107185976783564636254109652100447924771419185729101268089042517488738002609526271593489332713785959458695183935949565274678476446334480810279865548643309877991511558673337937409024 >>> (7*index c a b)) % 128

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem decrease (c d l r : Bool) (a b : East)
    (lit : (c||d)=true) (different : read a.one c d a.two≠read b.one c d b.two) :
    grade d (adv c a l) (adv c b r)≤grade c a b := by
  rcases a with ⟨p,q,s⟩
  rcases b with ⟨u,v,w⟩
  decide +revert

private def hasLeft (c : Bool) (a b : East) := (170474140767583275865072315522036859393:Nat).testBit (index c a b)
private def hasRight (c : Bool) (a b : East) := (173132596917299267761251285244301279813:Nat).testBit (index c a b)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem links (c : Bool) (a b d : East) (h : grade c a b=grade c b d) :
    hasRight c a b=true ∧ hasLeft c b d=true := by
  rcases a with ⟨p,q,r⟩
  rcases b with ⟨s,t,u⟩
  rcases d with ⟨v,w,x⟩
  decide +revert

/-- Three overlapping period-lag comparisons of one grade share the
    middle profile. If the middle pair differs, both neighbors and the
    common center must be black. -/
private theorem overlap (c : Bool) (older a b newer : East)
    (left_ : grade c older a=grade c a b) (right_ : grade c a b=grade c b newer)
    (ne : a≠b) : c=true ∧ a.one=true ∧ b.one=true := by
  have l:=(links c older a b left_).2
  have r:=(links c a b newer right_).1
  clear left_ right_ older newer
  rcases a with ⟨e,f,g⟩
  rcases b with ⟨i,j,k⟩
  decide +revert

private theorem impossible (c : Nat→Bool) (y : Nat→East) (east : Nat→Bool) (P : Nat)
    (local_ : ∀t,y (t+1)=adv (c t) (y t) (east t))
    (repeat_ : ∀t,c (t+P)=c t) (lit : ∀t,(c t || c (t+1))=true)
    (flip : ∀t,read (y t).one (c t) (c (t+1)) (y t).two ≠
      read (y (t+P)).one (c t) (c (t+1)) (y (t+P)).two) : False := by
  classical
  let score (t : Nat) := grade (c t) (y t) (y (t+P))
  have descending (t : Nat) : score (t+1)≤score t := by
    dsimp [score]
    rw [show t+1+P=t+P+1 by omega,local_ (t+P),repeat_ t,local_ t]
    exact decrease _ _ _ _ _ _ (lit t) (flip t)
  let attained (n : Nat) := ∃ t,score t=n
  have exists_ : ∃ n, attained n := ⟨score 0,0,rfl⟩
  let m:=Nat.find exists_
  obtain ⟨A,start⟩ : attained m := Nat.find_spec exists_
  have flat (s : Nat) : score (A+s)=m := by
    induction s with
    | zero => simpa only [Nat.add_zero] using start
    | succ s ih =>
      have top:=descending (A+s)
      have low := Nat.find_min' exists_ (show attained (score (A+(s+1))) from ⟨_,rfl⟩)
      change m≤_ at low
      rw [ih] at top
      exact Nat.le_antisymm (by simpa only [Nat.add_assoc] using top) low
  have triple (s : Nat) : c (A+s+P)=true ∧ (y (A+s+P)).one=true := by
    let n:=A+s
    have aa : score n=m := flat s
    have bb : score (n+P)=m := by simpa only [n,Nat.add_assoc] using flat (s+P)
    have cc : score (n+P+P)=m := by simpa only [n,Nat.add_assoc] using flat (s+P+P)
    have ab:=aa.trans bb.symm
    have bc:=bb.trans cc.symm
    simp only [score,repeat_ (n+P),repeat_ n] at ab bc
    have ne : y (n+P)≠y (n+P+P) := by
      intro h
      have d:=flip (n+P)
      rw [h] at d
      exact d rfl
    obtain ⟨center_,first_,_⟩:=overlap (c n) _ _ _ _ ab bc ne
    exact ⟨(repeat_ n).trans center_,first_⟩
  obtain ⟨a,b⟩:=triple 0
  obtain ⟨_,d⟩:=triple 1
  simp only [Nat.add_zero] at a b
  rw [show A+1+P=A+P+1 by omega,local_] at d
  change rule (c (A+P)) (y (A+P)).one (y (A+P)).two=true at d
  simp [rule,a,b] at d

/-- An arbitrary genuine history with a periodic center and complementary
    complete two-tick block on that lag has arbitrarily late consecutive
    white center ticks. No bound is placed on the period or the transient. -/
theorem white_pair (u : History) (law : Genuine u) (x : Int) (T P : Nat)
    (ctr : ∀t≥T,u (t+P) x=u t x)
    (flip : ∀t≥T,block u x (t+P)= !block u x t) (N : Nat) :
    ∃ t≥N,u t x=false ∧ u (t+1) x=false := by
  by_contra! none
  let A:=max T N
  let c (s : Nat):=u (A+s) x
  let y (s : Nat):=sample u (A+s) x
  apply impossible c y (fun s=>u (A+s) (x+4)) P
  · intro s
    exact genuine u law x (A+s)
  · intro s
    simpa only [c,Nat.add_assoc] using ctr (A+s) (by dsimp [A]; omega)
  · intro s
    by_cases v:c s=false
    · have n:=none (A+s) (by dsimp [A]; omega) v
      have yes : c (s+1)≠false := by simpa only [c,Nat.add_assoc] using n
      cases h:c (s+1) <;> simp_all
    · cases e:c s <;> simp_all
  · intro s
    let n:=A+s
    have q:=flip n (by dsimp [n,A]; omega)
    have c0:=ctr n (by dsimp [n,A]; omega)
    have c1:=ctr (n+1) (by dsimp [n,A]; omega)
    rw [extraction u law,extraction u law,show n+P+1=n+1+P by omega,c0,c1] at q
    have h:= (by decide : ∀ a b : Bool,b= !a → a≠b) _ _ q
    simpa only [c,y,sample,n,Nat.add_assoc] using h

end Rule30Submission.NoIsolatedFlip
