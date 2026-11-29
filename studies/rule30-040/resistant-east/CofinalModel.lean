import FastTick
import CofinalTable

namespace Rule30Submission.CofinalModel
open Rule30Submission.CofinalTable

def fieldBits (i shift width : Nat) : Nat :=
  ((chunks[i/32]?.getD 0) >>> (96*(i%32) + shift)) % (2^width)

def code (i : Nat) := fieldBits i 0 19
def cost (i : Nat) := fieldBits i 19 6
def policy (i : Nat) := fieldBits i 25 2
def succ (i c : Nat) := fieldBits i (27+12*c) 12
def startDist (i : Nat) := fieldBits i 75 7
def prev (i : Nat) := fieldBits i 82 12
def via (i : Nat) := fieldBits i 94 2

def valid (i : Nat) : Bool :=
  decide ((i=0 ∨ code (i-1)<code i) ∧ cost i ≤ 41 ∧ policy i < 4 ∧
    (if i=goalIndex then cost i=0 else cost (succ i (policy i)) < cost i) ∧
    (if i=entryIndex then startDist i=0 else
      prev i<3336 ∧ via i<4 ∧ succ (prev i) (via i)=i ∧ startDist (prev i)<startDist i) ∧
    ∀ c : Fin 4, succ i c < 3336 ∧ Rule30Submission.FastTick.double (code i) c = code (succ i c))


def group (q : Nat) : Bool :=
  (List.range 32).all (fun d => let i := 32*q+d; decide (3336 ≤ i) || valid i)

end Rule30Submission.CofinalModel
