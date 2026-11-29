import NestSlice
import Interior

namespace Rule30Submission.NestWhole
open Rule30Submission.SourceMemory Rule30Submission.Scale

/-- An arbitrary emission field restricted to one absolute age. -/
def row (B : Nat) (f : Field) (t : Nat) (x : Int) : Bool :=
  decide (t=B) && f x

/-- A basis element for the vector space of single-age inputs. -/
def atom (B : Nat) (y : Int) (t : Nat) (x : Int) : Bool :=
  decide (t=B) && decide (x=y)

private def cut (n B : Nat) (f : Field) (t : Nat) (x : Int) :=
  row B f t x && decide (x.natAbs<n)

private theorem localize (w : Nat) (q v : Nat → Field) (t : Nat)
    (eqv : ∀ a x, x.natAbs<w → q a x=v a x) :
    response q w t 0=response v w t 0 := by
  apply Interior.causal
  intro s y hy₁ hy₂
  exact eqv _ _ (by omega)

private def scale (b : Bool) (q : Nat → Field) (t : Nat) (x : Int) :=
  b && q t x

private theorem zero_response (w t : Nat) : response (fun _ _ => false) w t 0=false := by
  induction w using Nat.twoStepInduction generalizing t with
  | zero => rfl
  | one => rfl
  | more n ih jh => simp [response,ih,jh]

private theorem scale_read (b : Bool) (q : Nat → Field) (w t : Nat) :
    response (scale b q) w t 0 = (b && response q w t 0) := by
  cases b
  · rw [show scale false q = fun _ _ => false by funext a x; simp [scale],zero_response]; rfl
  · rw [show scale true q = q by funext a x; simp [scale]]; simp

private theorem add_shell (n B : Nat) (f : Field) :
    cut (n+1) B f = fun a => add (cut n B f a)
      (add (scale (f n) (atom B n) a)
        (scale (decide (n≠0) && f (- (n:Int))) (atom B (- (n:Int))) a)) := by
  funext a x
  by_cases e : a=B
  · by_cases eqv : x.natAbs = n
    · rcases le_or_gt 0 x with pos|neg
      · have ex : x=(n:Int) := by omega
        by_cases z : n=0
        · have hx : x=0 := by omega
          simp [z,hx,cut,row,scale,atom,add,e]
        · subst x; simp [cut,row,scale,atom,add,e,z,show (n:Int)≠ -(n:Int) by omega]
      · have ex : x= -(n:Int) := by omega
        have nz : n≠0 := by omega
        subst x
        simp [cut,row,scale,atom,add,e,nz,show -(n:Int)≠ (n:Int) by omega]
    · have hn : x≠(n:Int) := by omega
      have hp : x≠ -(n:Int) := by omega
      have iff : (x.natAbs<n+1) ↔ x.natAbs<n := by omega
      simp [cut,row,scale,atom,add,e,hn,hp,iff]
  · simp [cut,row,scale,atom,add,e]

/-- A reflection orbit has two members except at zero, which is counted once. -/
def shell (h : Nat) (f : Field) := xor (f h) (decide (h≠0) && f (-(h:Int)))

/-- If the response to each basis pulse selects exactly one radius inside the
    spatial footprint, the complete arbitrary input at that age reads its shell. -/
theorem fold (B w t h : Nat) (f : Field) (inside : h<w)
    (point : ∀ y : Int, y.natAbs<w →
      response (atom B y) w t 0=decide (y.natAbs=h)) :
    response (row B f) w t 0=shell h f := by
  have aux (n : Nat) (bound : n≤w) :
      response (cut n B f) w t 0 = (decide (h<n) && shell h f) := by
    induction n with
    | zero =>
      rw [show cut 0 B f = fun _ _ => false by funext a x; simp [cut],zero_response]; simp
    | succ n ih =>
      rw [add_shell,Region.linear,Region.linear,scale_read,scale_read,ih (by omega),
        point (n:Int) (by simpa using (show n<w by omega)),
        point (-(n:Int)) (by simpa using (show n<w by omega))]
      by_cases eqv : n=h
      · subst n; simp [shell]
      · have iff : (h<n+1) ↔ h<n := by omega
        simp [eqv,iff]
  rw [localize w (row B f) (cut w B f) t (by intro a x hx; simp [cut,hx]),aux w (le_refl _)]
  simp [inside]

/-- The selected absolute age of *any* emission field reduces to one shell. -/
theorem dyadic (r w t : Nat) (f : Field) (lo : 2^r≤w) (hi : w<2*2^r) :
    response (row (t+(2^r-1)) f) w t 0=shell (w-2^r) f := by
  have pos := Nat.two_pow_pos r
  exact fold _ _ _ _ f (by omega) (fun y _ => NestSlice.young r w t y lo hi)

/-- At these radii the selected shell lies inside the forward cone. Hence
    the genuine Rule 30 core slice has precisely the same two-bond readout. -/
theorem core_genuine (r w t : Nat) (lo : 2^r≤w) (hi : w<2*2^r) :
    response (row (t+(2^r-1)) (Interior.core t (t+(2^r-1)))) w t 0 =
      shell (w-2^r) (Q (t+(2^r-1))) := by
  rw [dyadic _ _ _ _ lo hi]
  have pos := Nat.two_pow_pos r
  have p : (|(↑(w-2^r):Int)| ≤ (↑(t+(2^r-1)):Int)-t) := by rw [abs_le]; omega
  have n : (|-(↑(w-2^r):Int)| ≤ (↑(t+(2^r-1)):Int)-t) := by rw [abs_neg]; exact p
  simp only [shell,Interior.core,ite_eq_left p,ite_eq_left n]

/-- Delete the entire selected age while preserving all other core emissions. -/
def without (B : Nat) (q : Nat → Field) (a : Nat) (x : Int) :=
  decide (a≠B) && q a x

theorem split_core (r w t : Nat) (lo : 2^r≤w) (hi : w<2*2^r) :
    response (Interior.core t) w t 0 =
      xor (shell (w-2^r) (Q (t+(2^r-1))))
          (response (without (t+(2^r-1)) (Interior.core t)) w t 0) := by
  let B := t+(2^r-1)
  have split : (Interior.core t) = fun a => add (row B (Interior.core t B) a)
        (without B (Interior.core t) a) := by
    funext a x
    by_cases h : a=B <;> simp [row,without,add,h]
  conv_lhs => rw [split]
  rw [Region.linear,core_genuine _ _ _ lo hi]

open Ruliology.CellularAutomata

private theorem bond_packed (B j : Nat) :
    Q B ((j:Int)-B) =
      ((Rule30Window.row B B).testBit j && (Rule30Window.row B B).testBit (j+1)) := by
  simp only [Rule30Window.row_testBit B B (le_refl _),Q]
  congr 2
  omega

set_option maxRecDepth 10000 in
theorem shell_controls :
    shell 0 (Q 1041)=false ∧ Q 2321 256=true ∧ Q 2321 (-256)=false ∧ shell 256 (Q 2321)=true := by
  have a := bond_packed 1041 1041
  have b := bond_packed 2321 2577
  have c := bond_packed 2321 2065
  change Q 1041 0 = _ at a
  change Q 2321 256 = _ at b
  change Q 2321 (-256) = _ at c
  have u : Q 1041 0=false := a.trans (by decide +kernel)
  have v : Q 2321 256=true := b.trans (by decide +kernel)
  have z : Q 2321 (-256)=false := c.trans (by decide +kernel)
  simp [shell,u,v,z]

end Rule30Submission.NestWhole
