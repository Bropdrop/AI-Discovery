import Joint
import Poly

namespace Rule30Submission.EtherOrbit
open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30Ether
open Rule30Submission.EastOp

/-- Any spacetime translation of the official ether has spatial displacement
zero modulo seven. The four rows and seven possible spatial phases suffice. -/
private theorem ether_translation (s : Nat)
    (reads : ∀ d : Nat, ether (3+6*d) (s+1)=ether (3+6*(d+s)) 1) : 7∣s := by
  have tab : ∀ r : Fin 7, ∀ q : Fin 4,
      (∀ d : Fin 7,ether (3+6*d.val) (q.val+1)=ether (3+6*(d.val+r.val)) 1) → r.val=0 := by decide
  have zero := tab ⟨s%7,by omega⟩ ⟨s%4,by omega⟩ (fun d =>
    (ether_congr rfl (show (s%4+1)%4=(s+1)%4 by omega)).trans ((reads d.val).trans
      (ether_congr (by change (3+6*(d.val+s))%7=(3+6*(d.val+s%7))%7; omega) rfl)))
  exact Nat.dvd_of_mod_eq_zero zero

/-- A late western half-plane on the 7×4 ether forces infinitely many
different diagonal shifts of the center, if the initial east was white.
An odd factor is simultaneously mandatory and removable in any period. -/
theorem distinct (v : Int→Bool) (T : Nat) (initial : ∀ j : Nat,0<j → v (j:Int)=false)
    (west : ∀ d t : Nat,evol v (T+t) (-(d:Int))=ether (3+6*d) (t+1)) :
    Function.Injective (fun k : Nat=>(E^[k]) (fun t=>evol v t 0)) := by
  classical
  let c := fun t=>evol v t 0
  have seven (s : Nat) (closed : (E^[s]) c=c) : 7∣s := by
    have slide := EastOp.translation (evol v) (fun _ _=>rfl) initial s closed
    apply ether_translation
    intro d
    have shift:=slide T (-((d+s:Nat):Int))
    rw [show -((d+s:Nat):Int)+s= -(d:Int) by omega,west d s] at shift
    exact shift.trans (by simpa using west (d+s) 0)
  have none : ¬∃s : Nat,0<s ∧ (E^[s]) c=c := by
    intro exists_
    let s:=Nat.find exists_
    obtain ⟨pos,closed⟩:=Nat.find_spec exists_
    change 0<s at pos
    change (E^[s]) c=c at closed
    obtain ⟨q,multiple⟩ := seven s closed
    have id_ : s=q*(2*3+1) := by omega
    have reduced := (odd_factor q 3 c).mp (id_ ▸ closed)
    exact Nat.find_min exists_ (show q<s by omega) ⟨by omega,reduced⟩
  have separate (a b : Nat) (less : a<b) (eqn : (E^[a]) c=(E^[b]) c) : False := by
    have eqn' :=eqn.symm
    rw [show b=a+(b-a) by omega,Function.iterate_add_apply] at eqn'
    exact none ⟨b-a,by omega,EastOp.faithful a eqn'⟩
  intro a b eqn
  rcases lt_trichotomy a b with less|same|more
  · exact False.elim (separate a b less eqn)
  · exact same
  · exact False.elim (separate b a more eqn.symm)

/-- One genuine full history per arbitrarily prescribed agreement depth n.
Its entire positive side is initially blank. It preserves the indicated
singleton spacetime cone and has an eventually alternating center, yet all
normalized spatial iterates of that center are different. -/
theorem alternating_infinite_orbit (n : Nat) : ∃ v : Int→Bool,
    (∀ x, -(n:Int)≤x → v x=seed x) ∧
    (∀ (t:Nat) (x:Int), (t:Int)-n≤x → evol v t x=cell t x) ∧
    (∀ t, evol v (n+20+t) 0=decide (t%2=0)) ∧
    Function.Injective (fun k : Nat=>(E^[k]) (fun t=>evol v t 0)) := by
  obtain ⟨v,start,cone,alt,west,_⟩ := JointAncestry.delayed_control n
  refine ⟨v,start,cone,alt,distinct v (n+20) ?_ west⟩
  intro j pos
  rw [start _ (by omega)]
  exact decide_eq_false (by omega : (j:Int)≠0)

end Rule30Submission.EtherOrbit
