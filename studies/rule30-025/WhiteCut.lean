import R019

namespace Rule30Submission.WhiteCut
open Ruliology.CellularAutomata Rule30Jen
open Rule30Submission.SourceMemory

def trim (k : Int) (z : Field) : Field := fun x => if x≤k then z x else false
def white (t : Nat) (j : Int) := cell t j=false ∧ cell t (j+1)=false
def exactCut (t : Nat) (k j : Int) :=
  trim j (cell (t+1))=add (L (trim k (cell t))) (trim j (Q t))

private theorem genuine (t : Nat) (x : Int) :
    cell (t+1) x=xor (L (cell t) x) (Q t x) := by
  exact (by decide : ∀ a b c : Bool,rule a b c=xor (three a b c) (b && c)) _ _ _

private theorem compatible (t : Nat) (k j : Int) :
    exactCut t k j ↔ trim j (L (cell t))=L (trim k (cell t)) := by
  constructor
  · intro h; funext x; have e := congrFun h x
    by_cases v : x≤j
    · simp only [trim,add,ite_eq_left v,genuine,Bool.xor_left_inj] at e
      simpa only [trim,ite_eq_left v] using e
    · simpa only [trim,add,ite_eq_right v,Bool.xor_false] using e
  · intro h; funext x; have e := congrFun h x
    by_cases v : x≤j
    · simp only [trim,ite_eq_left v] at e
      simp only [trim,add,ite_eq_left v,genuine,e]
    · simp only [trim,ite_eq_right v] at e
      simpa only [trim,add,ite_eq_right v,Bool.xor_false] using e

private theorem local_iff (z : Field) (k j : Int) (speed : k-1≤j ∧ j≤k+1) :
    trim j (L z)=L (trim k z) ↔ z j=false ∧ z (j+1)=false := by
  constructor
  · intro h
    have mid := congrFun h k
    have next := congrFun h (k+1)
    rcases (show j=k-1 ∨ j=k ∨ j=k+1 by omega) with e|e|e <;> subst j
    · simp [trim,L,three] at mid next
      exact ⟨mid.trans next,by simpa using next⟩
    · simp [trim,L,three] at mid next
      exact ⟨next,by simpa [next] using mid⟩
    · simp [trim,L,three] at mid next
      have z0 : z (k+1)=false := (by decide : ∀ a b : Bool, xor a b=a → b=false) _ _ mid
      exact ⟨z0,(by decide : ∀ a b c : Bool, xor a (xor b c)=a → b=false → c=false) _ _ _ next z0⟩
  · rintro ⟨a,b⟩; funext x
    by_cases v : x<j
    · by_cases far : x+1≤k
      · simp only [trim,L,ite_eq_left (show x≤j by omega),ite_eq_left (show x-1≤k by omega),
          ite_eq_left (show x≤k by omega),ite_eq_left far]
      · have p : x=j-1 := by omega
        subst x; simp [trim,L,three,a,show j-1≤k by omega,show j-1-1≤k by omega]
    by_cases e : x=j
    · subst x
      simp only [trim,L,three,ite_eq_left (show j≤j by omega),ite_eq_left (show j-1≤k by omega),a,b]
      simp
    · have v' : ¬x≤j := by omega
      by_cases p : x=j+1
      · subst x
        simp [trim,L,three,a,b,show ¬j+1+1≤k by omega]
      · by_cases u : x=j+2
        · subst x
          simp [trim,L,three,b,show j+2-1=j+1 by omega,show ¬j+2≤k by omega,show ¬j+2+1≤k by omega]
        · simp [trim,L,three,v',show ¬x-1≤k by omega,show ¬x≤k by omega,show ¬x+1≤k by omega]

theorem exact_iff_white (t : Nat) (k j : Int) (speed : k-1≤j ∧ j≤k+1) :
    exactCut t k j ↔ white t j :=
  (compatible t k j).trans (local_iff _ _ _ speed)

-- Black endpoints enclose a white run. The strict interior may be empty.
def walls (t : Nat) (a b : Int) := cell t a=true ∧ cell t b=true ∧
  ∀ x, a<x → x<b → cell t x=false

private theorem erode (t : Nat) (a b : Int) (wide : a+2<b) (w : walls t a b) :
    walls (t+1) (a+1) (b-1) := by
  obtain ⟨l,r,inside⟩ := w
  refine ⟨?_,?_,?_⟩
  · change rule (cell t (a+1-1)) (cell t (a+1)) (cell t (a+1+1))=true
    rw [show a+1-1=a by omega,l,inside _ (by omega) (by omega),inside _ (by omega) (by omega)]; rfl
  · change rule (cell t (b-1-1)) (cell t (b-1)) (cell t (b-1+1))=true
    rw [show b-1+1=b by omega,r,inside _ (by omega) (by omega),inside _ (by omega) (by omega)]; rfl
  · intro x hx hy; change rule _ _ _=false
    rw [inside (x-1) (by omega) (by omega),inside x (by omega) (by omega),inside (x+1) (by omega) (by omega)]; rfl

theorem trapped (t n : Nat) (a b : Int) (r : Nat → Int)
    (w : walls t a b) (start : a<r 0 ∧ r 0+1<b)
    (pairs : ∀ j≤n, white (t+j) (r j))
    (speed : ∀ j<n, r j-1≤r (j+1) ∧ r (j+1)≤r j+1) :
    walls (t+n) (a+n) (b-n) ∧ a+n<r n ∧ r n+1<b-n := by
  induction n with
  | zero => simpa using And.intro w start
  | succ n ih =>
    obtain ⟨old,lo,hi⟩ := ih (fun j h => pairs j (by omega)) (fun j h => speed j (by omega))
    have nw := erode (t+n) (a+n) (b-n) (by omega) old
    have move := speed n (by omega)
    have whites := pairs (n+1) (by omega)
    have hit (x : Int) (black : cell (t+n+1) x=true) :
        r (n+1)≠x ∧ r (n+1)+1≠x := by
      constructor <;> intro e
      · have z := whites.1; rw [e] at z; exact Bool.noConfusion (black.symm.trans z)
      · have z := whites.2; rw [e] at z; exact Bool.noConfusion (black.symm.trans z)
    have p := hit _ nw.1
    have q := hit _ nw.2.1
    refine ⟨?_,by omega,by omega⟩
    simpa only [Nat.add_assoc,Nat.cast_succ,←Int.add_assoc,Int.sub_sub] using nw

theorem lifetime (t n : Nat) (a b : Int) (r : Nat → Int)
    (w : walls t a b) (start : a<r 0 ∧ r 0+1<b)
    (pairs : ∀ j≤n, white (t+j) (r j))
    (speed : ∀ j<n, r j-1≤r (j+1) ∧ r (j+1)≤r j+1) :
    2*(n:Int)+3≤b-a := by
  have h := trapped t n a b r w start pairs speed
  omega

private theorem enclose (t : Nat) (x : Int) (hl : -(t:Int) ≤ x) (hr : x+1 ≤ (t:Int))
    (pair : white t x) :
    ∃ a b : Int, -(t:Int)≤a ∧ b≤(t:Int) ∧ walls t a b ∧ a<x ∧ x+1<b := by
  let d := (x+(t:Int)).toNat
  let e := ((t:Int)-(x+1)).toNat
  have hd : (d:Int)=x+t := Int.toNat_of_nonneg (by omega)
  have he : (e:Int)=(t:Int)-(x+1) := Int.toNat_of_nonneg (by omega)
  have left : ∃ j : Nat, cell t (x-j)=true :=
    ⟨d,by rw [show x-(d:Int)= -(t:Int) by omega]; exact cell_left_edge _⟩
  have right : ∃ j : Nat, cell t (x+1+j)=true :=
    ⟨e,by rw [show x+1+(e:Int)=(t:Int) by omega]; exact Rule30Diagonals.R_zero _⟩
  let l := Nat.find left
  let u := Nat.find right
  have bl : cell t (x-l)=true := Nat.find_spec left
  have br : cell t (x+1+u)=true := Nat.find_spec right
  have lpos : 0<l := by
    by_contra! z; have p : x-(l:Int)=x := by omega
    rw [p,pair.1] at bl; contradiction
  have upos : 0<u := by
    by_contra! z; have p : x+1+(u:Int)=x+1 := by omega
    rw [p,pair.2] at br; contradiction
  have ld : l≤d := Nat.find_min' left (by rw [show x-(d:Int)= -(t:Int) by omega]; exact cell_left_edge _)
  have ue : u≤e := Nat.find_min' right (by rw [show x+1+(e:Int)=(t:Int) by omega]; exact Rule30Diagonals.R_zero _)
  refine ⟨x-l,x+1+u,by omega,by omega,⟨bl,br,?_⟩,by omega,by omega⟩
  intro y low high
  cases h : cell t y with
  | false => rfl
  | true =>
    exfalso
    by_cases hxy : y≤x
    · have hcast : (((x-y).toNat):Int)=x-y := Int.toNat_of_nonneg (by omega)
      have bad := Nat.find_min' left (m := (x-y).toNat)
        (by rw [show x-((x-y).toNat:Int)=y by omega]; exact h)
      change l≤_ at bad; omega
    · have hcast : (((y-(x+1)).toNat):Int)=y-(x+1) := Int.toNat_of_nonneg (by omega)
      have bad := Nat.find_min' right (m := (y-(x+1)).toNat)
        (by rw [show x+1+((y-(x+1)).toNat:Int)=y by omega]; exact h)
      change u≤_ at bad; omega

theorem singleton_bound (t n : Nat) (r : Nat → Int) (hl : -(t:Int)≤r 0) (hr : r 0+1≤(t:Int))
    (pairs : ∀ j≤n, white (t+j) (r j))
    (speed : ∀ j<n, r j-1≤r (j+1) ∧ r (j+1)≤r j+1) :
    2*(n:Int)+3 ≤ 2*(t:Int) := by
  have p := pairs 0 (by omega)
  obtain ⟨a,b,lo,hi,w,x,y⟩ := enclose t _ hl hr p
  have finite := lifetime t n a b r w ⟨x,y⟩ pairs speed
  omega

theorem exact_cut_lifetime (t n : Nat) (k : Nat → Int)
    (hl : -(t:Int)≤k 1) (hr : k 1+1≤(t:Int))
    (speed : ∀ j≤n, k j-1≤k (j+1) ∧ k (j+1)≤k j+1)
    (ok : ∀ j≤n, exactCut (t+j) (k j) (k (j+1))) :
    2*(n:Int)+3 ≤ 2*(t:Int) := by
  apply singleton_bound t n (fun j => k (j+1)) hl hr
  · intro j h; exact (exact_iff_white _ _ _ (speed _ h)).mp (ok _ h)
  · intro j h; exact speed (j+1) (by omega)

end Rule30Submission.WhiteCut
