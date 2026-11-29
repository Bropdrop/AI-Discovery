import R033

namespace Rule30Submission.ProbeKernel
open Ruliology.CellularAutomata.Rule30Realization

/-- One local reading may depend nonlinearly on several spacetime bits. -/
structure Probe where
  cells : List (Nat × Int)
  readout : List Bool → Bool

/-- Initial sites that can influence at least one input to the probe. -/
def touches (p : Probe) (x : Int) : Prop :=
  ∃ c∈p.cells, c.2-(c.1:Int)≤x ∧ x≤c.2+(c.1:Int)

def observe (v : Int→Bool) (p : Probe) : Bool :=
  p.readout (p.cells.map (fun c=>evol v c.1 c.2))

/-- An unrestricted finite XOR of local readings. -/
def parity (v : Int→Bool) (ps : List Probe) : Bool :=
  (ps.map (observe v)).foldr xor false

/-- Apply the selected flips to the initial row. -/
def toggle {k : Nat} (v : Int→Bool) (pos : Fin k→Int) (a : Fin k→Bool) (x : Int) : Bool :=
  xor (v x) (decide (∃ i,pos i=x ∧ a i=true))

/-- Each individual probe sees at most one of the possible defect sites.
    An entire test can see all defect sites. -/
def Separated {k m : Nat} (pos : Fin k→Int) (tests : Fin m→List Probe) : Prop :=
  ∀ j p,p∈tests j → ∀ i l,touches p (pos i) → touches p (pos l) → i=l

end Rule30Submission.ProbeKernel
