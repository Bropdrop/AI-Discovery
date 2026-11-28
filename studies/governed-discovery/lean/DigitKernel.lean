import DigitAutomaton
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Range

/-! The sections of a target sequence give its canonical reachable digit automaton.
The finite-kernel characterization is the classical one for automatic sequences. -/

namespace GovernedDiscovery.DigitAutomaton

def kernel {α : Type u} (d : Nat) (a : Nat → α) : Set (Nat → α) :=
  Set.range fun w : List (Fin d) => residual a w

private theorem word_bound {d : Nat} (w : List (Fin d)) : wordValue w<d^w.length := by
  induction w with
  | nil => simp [wordValue]
  | cons r w ih =>
    change d*wordValue w+r.val < d^(w.length+1)
    rw [Nat.pow_succ']
    have h := Nat.mul_le_mul_left d (show wordValue w+1 ≤ d^w.length by omega)
    rw [Nat.mul_add,Nat.mul_one] at h
    have := r.isLt
    omega

private theorem word_for_residue {d : Nat} (hd : 0<d) :
    ∀ e b : Nat, b<d^e → ∃ w : List (Fin d), w.length=e ∧ wordValue w=b
  | 0,b,h => ⟨[],rfl,by simp [wordValue] at *;omega⟩
  | e+1,b,h => by
    have bound : b/d<d^e := (Nat.div_lt_iff_lt_mul hd).mpr (by simpa [Nat.pow_succ] using h)
    obtain ⟨w,len,val⟩ := word_for_residue hd e (b/d) bound
    refine ⟨⟨b%d,Nat.mod_lt _ hd⟩::w,by simp [len],?_⟩
    simp [wordValue,val,Nat.div_add_mod]

/-- The word definition enumerates exactly the classical d-kernel. -/
theorem mem_kernel_iff {d : Nat} (hd : 0<d) (a f : Nat → α) :
    f∈kernel d a ↔ ∃ e b : Nat, b<d^e ∧ f=(fun n => a (d^e*n+b)) := by
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨w.length,wordValue w,word_bound w,funext fun n => residual_formula a w n⟩
  · rintro ⟨e,b,h,rfl⟩
    obtain ⟨w,rfl,rfl⟩ := word_for_residue hd e b h
    exact ⟨w,funext fun n => residual_formula a w n⟩

/-- Canonical transition between distinct residual functions of the target. -/
def canonicalStep {d : Nat} {a : Nat → α} (q : kernel d a) (r : Fin d) : kernel d a :=
  ⟨digitSection q.val r, by
    obtain ⟨w,hw⟩ := q.property
    refine ⟨w++[r], ?_⟩
    change residual a (w++[r]) = digitSection q.val r
    change residual a w = q.val at hw
    rw [residual_append,hw]; rfl⟩

def initialResidual {d : Nat} (a : Nat → α) : kernel d a := ⟨a,⟨[],rfl⟩⟩

theorem canonical_realizes {d : Nat} (a : Nat → α) :
    Realizes (canonicalStep (d:=d) (a:=a)) (fun q => q.val 0) (fun q => q.val) :=
  ⟨fun _ => rfl,fun _ _ _ => rfl⟩

theorem canonical_accessible {d : Nat} (a : Nat → α) (q : kernel d a) :
    ∃ w, run canonicalStep (initialResidual a) w=q := by
  obtain ⟨w,h⟩ := q.property
  refine ⟨w,Subtype.ext ?_⟩
  exact (residual_state (canonical_realizes (d:=d) a).2 (initialResidual a) w).symm.trans h

theorem canonical_generates {d : Nat} (hd : 1<d) (a : Nat → α) (q : kernel d a) (n : Nat) :
    eval hd canonicalStep (fun q => q.val 0) q n=q.val n :=
  congrFun (congrFun (eq_eval hd (canonical_realizes a)).symm q) n

private theorem kernel_subset_states {Q : Type v} {d : Nat} {step : Q → Fin d → Q} {b : Q → Nat → α}
    (hs : Branches step b) (q : Q) : kernel d (b q) ⊆ Set.range b := by
  rintro f ⟨w,rfl⟩
  refine ⟨run step q w,?_⟩
  change b (run step q w) = residual (b q) w
  exact (residual_state (b:=b) (step:=step) hs q w).symm

/-- Every deterministic realization has at least one state per distinct residual. -/
theorem state_lower_bound {d : Nat} {Q : Type v} [Finite Q] {step : Q → Fin d → Q}
    {b : Q → Nat → α} (hs : Branches step b) (q : Q) : (kernel d (b q)).ncard ≤ Nat.card Q := by
  calc
    _ ≤ (Set.range b).ncard := Set.ncard_le_ncard (kernel_subset_states hs q) (Set.finite_range b)
    _ ≤ Nat.card Q := by
      simpa only [Set.image_univ,Set.ncard_univ] using
        (Set.ncard_image_le (f:=b) (s:=Set.univ) (Set.toFinite _))

/-- Finite realizability of a prescribed sequence is equivalent to finiteness of
its digit kernel. The canonical construction attains the lower bound above. -/
theorem finite_realization_iff {d : Nat} (hd : 1<d) {α : Type u} (a : Nat → α) :
    (∃ (Q : Type u) (_ : Finite Q) (step : Q → Fin d → Q) (out : Q → α) (q : Q),
       Compatible hd step out ∧ a=eval hd step out q) ↔ (kernel d a).Finite := by
  constructor
  · rintro ⟨Q,finite,step,out,q,coherent,rfl⟩
    exact (Set.finite_range (eval hd step out)).subset (kernel_subset_states (eval_branch hd coherent) q)
  · intro h
    let q := initialResidual (d:=d) a
    refine ⟨kernel d a,h.to_subtype,canonicalStep,fun t=>t.val 0,q,
      must_be_compatible hd (canonical_realizes a),?_⟩
    exact funext fun n => (canonical_generates hd a q n).symm

#print axioms mem_kernel_iff
#print axioms canonical_accessible
#print axioms canonical_generates
#print axioms state_lower_bound
#print axioms finite_realization_iff

end GovernedDiscovery.DigitAutomaton
