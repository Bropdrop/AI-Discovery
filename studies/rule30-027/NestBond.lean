import Scale

namespace Rule30Submission.NestBond
open Ruliology.CellularAutomata Rule30Jen
open Rule30Submission.SourceMemory Rule30Submission.Scale

/-- The two-tick effective nonlinearity is a three-way bit selector. -/
def gate (a b c d : Bool) : Bool := if d then a else if c then !a else b

theorem single_gate (a b c d : Bool) :
    xor (xor (rule a b c && rule b c d) (b && c)) (xor (a && b) (c && d))
      =gate a b c d := by decide +revert

theorem actual (t : Nat) (x : Int) :
    response Q 2 t x=gate (cell t (x-1)) (cell t x) (cell t (x+1)) (cell t (x+2)) := by
  change xor (xor (xor (cell (t+1) x && cell (t+1) (x+1)) (cell t x && cell t (x+1))) false)
    (xor (cell t (x-1) && cell t (x-1+1)) (cell t (x+1) && cell t (x+1+1)))=_
  simp only [Bool.xor_false,Int.sub_add_cancel,show x+1+1=x+2 by omega]
  change xor (xor (rule _ _ _ && rule _ _ _) (_ && _)) _=_
  simp only [show x+1-1=x by omega,show x+1+1=x+2 by omega]
  exact single_gate _ _ _ _

/-- In a white pair of retained cells the source signals a run start
    on the interleaved, unobserved lattice. -/
theorem white_pair (t : Nat) (x : Int) (west : cell t x=false) (east : cell t (x+2)=false) :
    response Q 2 t x=(!cell t (x-1) && cell t (x+1)) := by
  rw [actual,west,east]
  cases cell t (x+1) <;> simp [gate]

/-- Three successive white retained cells prohibit adjacent simultaneous
    source emissions on their two intervening coarse intervals. -/
theorem white_triple (t : Nat) (x : Int) (a : cell t x=false) (b : cell t (x+2)=false)
    (c : cell t (x+4)=false) : (response Q 2 t x && response Q 2 t (x+2))=false := by
  rw [white_pair t x a b,white_pair t (x+2) b (by simpa only [show x+2+2=x+4 by omega] using c),
    show x+2-1=x+1 by omega]
  cases cell t (x+1) <;> simp

/-- At age zero even an entire retained lattice in translated coordinates
    can be identical at two observation sites with opposite effective sources. -/
theorem decimation_control :
    (∀ z : Int, cell 0 (-1+2*z) = cell 0 (1+2*z)) ∧
    response Q 2 0 (-1)=true ∧ response Q 2 0 1=false := by
  constructor
  · intro z; simp [cell,show (-1: Int)+2*z≠0 by omega,show (1:Int)+2*z≠0 by omega]
  · decide +kernel

theorem no_spatial_closure :
    ¬ ∃ g : Field → Bool, ∀ t x, response Q 2 t x = g (fun z => cell t (x+2*z)) := by
  rintro ⟨g,h⟩
  have a := h 0 (-1)
  have b := h 0 1
  have e := congrArg g (funext decimation_control.1)
  rw [decimation_control.2.1] at a
  rw [decimation_control.2.2] at b
  exact Bool.noConfusion (a.trans (e.trans b.symm))

/-- The same failure of a two-retained-cell selector also occurs on even sites. -/
theorem even_site_control :
    cell 2 (-4)=cell 2 0 ∧ cell 2 (-2)=cell 2 2 ∧
      response Q 2 2 (-4)=false ∧ response Q 2 2 0=true := by decide +kernel

end Rule30Submission.NestBond
