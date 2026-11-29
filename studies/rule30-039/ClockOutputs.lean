import MonoidCore

namespace Rule30Submission.ClockOutputs
open ClockMonoid

variable {Q : Type}

/-- All strings emitted on paths over a fixed clock with these endpoints. -/
def out (A : Bool → Rel Q) (l : Q→Bool) : List Bool → (Q×Q) → Set (List Bool)
  | [],p => {h | p.1=p.2 ∧ h=[]}
  | b::w,p => {h | ∃ j v, A b p.1 j ∧ v∈out A l w (j,p.2) ∧ h=l p.1::v}

private theorem cmp (a b : Bool) (x y : List Bool) : ((a::x)  !=  (b::y))=((a != b) || (x != y)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne,Bool.or_eq_true]
  constructor
  · intro h; by_cases z:a=b
    · exact Or.inr (fun e=>h (z ▸ e ▸ rfl))
    · exact Or.inl z
  · rintro (h|h) e
    · exact h (List.cons.inj e).1
    · exact h (List.cons.inj e).2

/-- Full product semantics for arbitrary endpoint pairs and both possible
initial and final flags. Comparing output words includes every source vertex. -/
theorem semantics (A : Bool → Rel Q) (l : Q→Bool) (w : List Bool) (p q : Q×Q) (i j : Bool) :
    word (letter A l) w (p.1,q.1,i) (p.2,q.2,j) ↔
    ∃ x∈out A l w p,∃ y∈out A l w q,j=(i || (x != y)) := by
  induction w generalizing i p q with
  | nil =>
    constructor
    · intro hg
      have eqn : (p.1,q.1,i)=(p.2,q.2,j):=hg
      obtain ⟨ep,eq,ij⟩:=Prod.mk_inj.mp eqn |>.imp_right Prod.mk_inj.mp
      exact ⟨[],⟨ep,rfl⟩,[],⟨eq,rfl⟩,by simp [ij]⟩
    · rintro ⟨_,⟨ep,rfl⟩,_,⟨eq,rfl⟩,ij⟩
      change (p.1,q.1,i)=(p.2,q.2,j)
      simp at ij
      rw [ep,eq,ij]
  | cons b w ih =>
    constructor
    · rintro ⟨⟨s,t,f⟩,⟨as_,at_,ef⟩,tail_⟩
      obtain ⟨x,hx,y,hy,fin⟩:=(ih (s,p.2) (t,q.2) f).mp tail_
      have flag_eq : f=(i || (l p.1 != l q.1)) := ef
      exact ⟨_,⟨s,x,as_,hx,rfl⟩,_,⟨t,y,at_,hy,rfl⟩,by simpa only [flag_eq,cmp,Bool.or_assoc] using fin⟩
    · rintro ⟨_,⟨s,x,m,hx,rfl⟩,_,⟨t,y,n,hy,rfl⟩,end_⟩
      exact ⟨(s,t,i || (l p.1 != l q.1)),⟨m,n,rfl⟩,(ih (s,p.2) (t,q.2) _).mpr
        ⟨x,hx,y,hy,by simpa only [cmp,Bool.or_assoc] using end_⟩⟩

/-- The two Boolean entries needed to compose detection of any disagreement. -/
def viable (R : Rel (PairState Q)) (p q : Q×Q) := R (p.1,q.1,true) (p.2,q.2,true)
def apart (R : Rel (PairState Q)) (p q : Q×Q) := R (p.1,q.1,false) (p.2,q.2,true)

/-- Once a mismatch has occurred the two paths may be continued independently. -/
theorem viable_iff (A : Bool → Rel Q) (l : Q→Bool) (w : List Bool) (p q : Q×Q) :
    viable (word (letter A l) w) p q ↔ (out A l w p).Nonempty ∧ (out A l w q).Nonempty := by
  rw [viable,semantics]; simp [Set.Nonempty]

theorem apart_iff (A : Bool → Rel Q) (l : Q→Bool) (w : List Bool) (p q : Q×Q) :
    apart (word (letter A l) w) p q ↔ ∃ x∈out A l w p,∃ y∈out A l w q,x≠y := by
  rw [apart,semantics];simp

/-- Reachability and possibility of disagreement suffice to compose. An
initial false flag can sometimes stay false even between two multi-output
endpoint pairs. That extra equality information is unnecessary here. -/
theorem multiply (A : Bool → Rel Q) (l : Q→Bool) (v w : List Bool) (p q : Q×Q) :
    let V:=word (letter A l) v
    let W:=word (letter A l) w
    apart (word (letter A l) (v++w)) p q ↔
      ∃ s t,(apart V (p.1,s) (q.1,t) ∧ viable W (s,p.2) (t,q.2)) ∨
            (viable V (p.1,s) (q.1,t) ∧ apart W (s,p.2) (t,q.2)) := by
  dsimp only
  rw [apart,append]
  constructor
  · rintro ⟨⟨s,t,flag⟩,old,new_⟩
    cases flag with
    | false =>
      obtain ⟨x,hx,y,hy,_⟩:=(semantics A l v (p.1,s) (q.1,t) false false).mp old
      exact ⟨s,t,Or.inr ⟨(viable_iff A l v _ _).mpr ⟨⟨x,hx⟩,⟨y,hy⟩⟩,new_⟩⟩
    | true => exact ⟨s,t,Or.inl ⟨old,new_⟩⟩
  · rintro ⟨s,t,(⟨old,new_⟩|⟨old,new_⟩)⟩
    · exact ⟨(s,t,true),old,new_⟩
    · obtain ⟨⟨x,hx⟩,y,hy⟩:=(viable_iff A l v _ _).mp old
      let flag := x != y
      have old' := (semantics A l v (p.1,s) (q.1,t) false flag).mpr ⟨x,hx,y,hy,by simp [flag]⟩
      obtain ⟨a,ha,b,hb,diff⟩:=(apart_iff A l w _ _).mp new_
      exact ⟨(s,t,flag),old',(semantics A l w (s,p.2) (t,q.2) flag true).mpr
        ⟨a,ha,b,hb,by simp [diff]⟩⟩

theorem reachable_multiply (A : Bool → Rel Q) (l : Q→Bool) (v w : List Bool) (p q : Q×Q) :
    viable (word (letter A l) (v++w)) p q ↔ ∃ s t,
      viable (word (letter A l) v) (p.1,s) (q.1,t) ∧
      viable (word (letter A l) w) (s,p.2) (t,q.2) := by
  rw [viable,append]
  constructor
  · rintro ⟨⟨s,t,f⟩,old,new_⟩
    obtain ⟨x,_,y,_,eq⟩:=(semantics A l v (p.1,s) (q.1,t) true f).mp old
    simp only [Bool.true_or] at eq
    subst f
    exact ⟨s,t,old,new_⟩
  · rintro ⟨s,t,h,g⟩; exact ⟨(s,t,true),h,g⟩

/-- This equivalence intentionally keeps the two entries false→true and
true→true. The unflagged equality relation need not be recoverable. -/
def Equivalent (A : Bool → Rel Q) (l : Q→Bool) (v w : List Bool) : Prop :=
  (∀ p q, viable (word (letter A l) v) p q ↔ viable (word (letter A l) w) p q) ∧
  (∀ p q, apart (word (letter A l) v) p q ↔ apart (word (letter A l) w) p q)

theorem congruent (A : Bool → Rel Q) (l : Q→Bool) {v v' w w' : List Bool}
    (h : Equivalent A l v v') (g : Equivalent A l w w') : Equivalent A l (v++w) (v'++w') := by
  constructor
  · intro p q; simp only [reachable_multiply,h.1,g.1]
  · intro p q; simp only [multiply,h.1,h.2,g.1,g.2]

/-- All powers and the locking decision are preserved by agreement on the two retained entries. -/
theorem same_rejection (A : Bool → Rel Q) (l : Q→Bool) {v w : List Bool}
    (h : Equivalent A l v w) : fork (word (letter A l) v) ↔ fork (word (letter A l) w) := by
  have many (n : Nat) : Equivalent A l (copies v n) (copies w n) := by
    induction n with
    | zero => exact ⟨fun _ _=>Iff.rfl,fun _ _=>Iff.rfl⟩
    | succ n ih => exact congruent _ _ h ih
  have diag (z : Q) (n : Nat) :
      power (word (letter A l) v) n (z,z,false) (z,z,true) ↔ power (word (letter A l) w) n (z,z,false) (z,z,true) := by
    simpa only [apart,blocks] using (many n).2 (z,z) (z,z)
  simp only [fork,diag]

end Rule30Submission.ClockOutputs
