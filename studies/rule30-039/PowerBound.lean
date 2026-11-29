import ClockLanguage

namespace Rule30Submission.PowerBound
open ClockMonoid

private theorem walks {X : Type} (r : Rel X) (n : Nat) (a b : X) :
    power r n a b ↔ ∃ f : Nat→X, f 0=a ∧ f n=b ∧ ∀ i, i < n → r (f i) (f (i+1)) := by
  let c : Bool→Rel X:=fun _=>r
  have eq (k : Nat) : word c (List.replicate k false)=power r k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ,word,ih];rfl
  simpa only [eq,List.length_replicate,c] using path c (List.replicate n false) a b

/-- Repeated states can be deleted even in a directed graph. The shortest
positive path between distinct endpoints visits at most |X| vertices. -/
theorem shorten {X : Type} [Fintype X] (r : Rel X) (a b : X) (apart : a≠b)
    (reachable : ∃ n,power r n a b) :
    ∃ n, 0<n ∧ n<Fintype.card X ∧ power r n a b := by
  classical
  let n:=Nat.find reachable
  have good : power r n a b := Nat.find_spec reachable
  obtain ⟨f,start,finish,edges⟩:=(walks r n a b).mp good
  have pos : 0<n := by
    by_contra! h
    have z : n=0:=by omega
    exact apart (start.symm.trans (z ▸ finish))
  have distinct (i j : Nat) (lt : i < j) (cap : j≤n) : f i≠f j := by
    intro same
    let skip:=j-i
    let m:=n-skip
    let g (d : Nat):=if d < i then f d else f (d+skip)
    have eq_ : i+skip=j:=by dsimp [skip];omega
    have before (d : Nat) (small : d ≤ i) : g d=f d := by
      by_cases e : d=i
      · subst d; simpa [g,eq_] using same.symm
      · simp [g,show d < i by omega]
    have after (d : Nat) (large : i≤d) : g d=f (d+skip) := by simp [g,show ¬ d < i by omega]
    have new_ : power r m a b := by
      apply (walks r m a b).mpr
      refine ⟨g,(before 0 (by omega)).trans start,?_,?_⟩
      · rw [after m (by dsimp [m,skip];omega),show m+skip=n by dsimp [m,skip];omega,finish]
      · intro d hd
        by_cases early : d < i
        · rw [before d (by omega),before (d+1) (by omega)];exact edges d (by omega)
        · rw [after d (by omega),after (d+1) (by omega),show d+1+skip=d+skip+1 by omega]
          exact edges _ (by dsimp [m,skip] at *;omega)
    have min_ : n≤m:=Nat.find_min' reachable new_
    dsimp [m,skip] at min_;omega
  let seen (i : Fin (n+1)):=f i.val
  have inj : Function.Injective seen := by
    intro x y hit;apply Fin.ext
    have hx:=x.isLt;have hy:=y.isLt
    rcases lt_trichotomy x.val y.val with h|h|h
    · exact False.elim (distinct _ _ h (by omega) hit)
    · exact h
    · exact False.elim (distinct _ _ h (by omega) hit.symm)
  have count:=Fintype.card_le_of_injective seen inj
  rw [Fintype.card_fin] at count
  exact ⟨n,pos,by omega,good⟩

/-- Finite block search sufficient to decide the strict positive-power test.
With N local states, fewer than 2N² copies of a proposed word suffice. -/
theorem finite_test {Q : Type} [Fintype Q] (r : Rel (PairState Q)) : fork r ↔
    ∃ s n,0<n ∧ n<2*(Fintype.card Q)^2 ∧ power r n (s,s,false) (s,s,true) := by
  constructor
  · rintro ⟨s,n,_,h⟩
    have apart : (s,s,false) ≠ (s,s,true) := by simp
    obtain ⟨m,hm,cap,walk⟩:=shorten r _ _ apart ⟨n,h⟩
    refine ⟨s,m,hm,?_,walk⟩
    simpa only [PairState,Fintype.card_prod,Fintype.card_bool,pow_two,Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using cap
  · rintro ⟨s,n,pos,_,walk⟩;exact ⟨s,n,pos,walk⟩

end Rule30Submission.PowerBound
