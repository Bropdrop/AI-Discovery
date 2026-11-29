import ClockGraph
import GraphBase
import Mathlib.Data.Nat.ModEq

namespace Rule30Submission.ClockRotate
open GraphLock ClockGraph

variable {Q V : Type}

/-- The phase of each finite execution depends only on its source and its length. -/
theorem phase (A : Bool → Q → Q → Prop) (w : List Bool) (q : Nat → Fin w.length × Q)
    (n : Nat) (step : ∀ i, i<n → Edge A w (q i) (q (i+1))) (i : Nat) (hi : i≤n) :
    (q i).1.val=((q 0).1.val+i)%w.length := by
  induction i with
  | zero => simp [Nat.mod_eq_of_lt (q 0).1.isLt]
  | succ i ih => rw [(step i (by omega)).1,ih (by omega),Nat.mod_add_mod, Nat.add_assoc]

/-- A return traverses a whole number of clock words from any phase. -/
theorem length_dvd (A : Bool → Q → Q → Prop) (w : List Bool) {x : Fin w.length × Q}
    {n : Nat} {q : Nat → Fin w.length × Q} (loop : Loop (Edge A w) x n q) : w.length∣n := by
  have eq:=phase A w q n loop.2.2 n (le_refl _)
  rw [loop.1,loop.2.1] at eq
  have con : x.1.val+n ≡ x.1.val+0 [MOD w.length] :=
    by simpa [Nat.ModEq,Nat.mod_eq_of_lt x.1.isLt] using eq.symm
  exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' _ con)

private def sandwich (n k : Nat) (u v : Nat → V) (t : Nat) :=
  if t<n-k then u (k+t) else if t<n-k+n then v (t-(n-k)) else u (t-(n-k+n))

private theorem middle {edge : V → V → Prop} {x : V} {n k : Nat} {u v : Nat → V}
    (hu : Loop edge x n u) (hv : Loop edge x n v) (i : Nat) (hi : i≤n) :
    sandwich n k u v (n-k+i)=v i := by
  by_cases h:i<n
  · simp [sandwich,h,show ¬n-k+i<n-k by omega]
  · have eq:i=n:=by omega
    subst i
    simp [sandwich,hu.1,hv.2.1,show ¬n-k+n<n-k by omega]

/-- Change the base of v using the suffix and prefix of u. Both compared loops
keep the same physical outer paths. Their middle words retain the differing bit. -/
private theorem sandwich_loop {edge : V → V → Prop} {x : V} {n k : Nat} {u v : Nat → V}
    (hu : Loop edge x n u) (hv : Loop edge x n v) (hk : k≤n) :
    Loop edge (u k) (n-k+n+k) (sandwich n k u v) := by
  have mid (i : Nat) (hi : i≤n) := middle (k:=k) hu hv i hi
  have front (i : Nat) (hi : i≤n-k) : sandwich n k u v i=u (k+i) := by
    by_cases h:i<n-k
    · simp [sandwich,h]
    · have idx : i=n-k := by omega
      subst i
      simpa [show k+(n-k)=n by omega,hu.2.1,hv.1] using mid 0 (Nat.zero_le n)
  have tail_ (j : Nat) : sandwich n k u v (n-k+n+j)=u j := by
    simp [sandwich,show ¬n-k+n+j<n-k by omega]
  refine ⟨by simpa using front 0 (Nat.zero_le _),tail_ k,?_⟩
  intro i hi
  by_cases first : i<n-k
  · rw [front i (by omega),front (i+1) (by omega)]
    simpa only [Nat.add_assoc] using hu.2.2 (k+i) (by omega)
  by_cases second : i<n-k+n
  · let j:=i-(n-k)
    have idx : n-k+j=i := by dsimp [j];omega
    rw [←idx,show n-k+j+1=n-k+(j+1) by omega,mid j (by dsimp [j];omega),
      mid (j+1) (by dsimp [j];omega)]
    exact hv.2.2 j (by dsimp [j];omega)
  · let j:=i-(n-k+n)
    have idx : n-k+n+j=i := by dsimp [j];omega
    rw [←idx,show n-k+n+j+1=n-k+n+(j+1) by omega,tail_ j,tail_ (j+1)]
    exact hu.2.2 j (by dsimp [j];omega)

/-- Testing equal-length loop words only at the unrotated clock phase suffices.
A common suffix and prefix of the first path transports every competing pair. -/
theorem at_zero (A : Bool → Q → Q → Prop) (w : List Bool) (l : Q → Bool) :
    Agree (Edge A w) (fun s=>l s.2) ↔
    ∀ (x : Fin w.length × Q) n (u v : Nat → Fin w.length × Q), x.1.val=0 →
      Loop (Edge A w) x n u → Loop (Edge A w) x n v →
        ∀ i,i<n → l (u i).2=l (v i).2 := by
  constructor
  · exact fun agree x n u v _ hu hv=>agree x n u v hu hv
  · intro zero x n u v hu hv i hi
    let k:=w.length-x.1.val
    have size := x.1.isLt
    have bound : k≤n := by
      have := Nat.le_of_dvd (show 0<n by omega) (length_dvd A w hu)
      dsimp [k];omega
    have low := phase A w u n hu.2.2 k bound
    rw [hu.1,show x.1.val+k=w.length by dsimp [k];omega,Nat.mod_self] at low
    have pair:=zero (u k) _ _ _ low (sandwich_loop hu hu bound) (sandwich_loop hu hv bound)
      (n-k+i) (by omega)
    simpa only [middle hu hu i (Nat.le_of_lt hi),middle hu hv i (Nat.le_of_lt hi)] using pair

end Rule30Submission.ClockRotate
