import R027

namespace Rule30Submission.Superpose
open Rule30Submission.SourceMemory Rule30Submission.Scale Rule30Submission.NestSlice

private def crop (q : Nat → Field) (s : Finset (Nat × Int)) (t : Nat) (x : Int) : Bool :=
  if (t,x)∈s then q t x else false

private theorem quiet (d t : Nat) (x : Int) : response (fun _ _ => false) d t x=false := by
  induction d using Nat.twoStepInduction generalizing t with
  | zero => rfl
  | one => rfl
  | more d ih jh => simp [response,ih,jh]

private theorem insert_field (q : Nat → Field) (p : Nat × Int) (s : Finset (Nat × Int)) (fresh : p∉s) :
    crop q (insert p s)=fun t => add (crop q s t)
      ((if q p.1 p.2 then pulse p.1 p.2 else fun _ _ => false) t) := by
  funext t x
  by_cases e : (t,x)=p
  · subst p
    cases h : q t x <;> simp [crop,add,pulse,fresh,h]
  · have off : pulse p.1 p.2 t x=false := by
      simp only [pulse]
      by_cases h : t=p.1
      · have hx : x≠p.2 := by rintro rfl; cases p; simp_all
        simp [hx]
      · simp [h]
    cases q p.1 p.2 <;> simp [crop,add,e,off]

private theorem finite_basis (q v : Nat → Field) (d A : Nat) (s : Finset (Nat × Int))
    (agree : ∀ p∈s, response (pulse p.1 p.2) d A 0=true → q p.1 p.2=v p.1 p.2) :
    response (crop q s) d A 0=response (crop v s) d A 0 := by
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert p s h ih =>
    have previous := ih (fun x hx => agree x (Finset.mem_insert_of_mem hx))
    have here := agree p (Finset.mem_insert_self ..)
    rw [insert_field q p s h,insert_field v p s h,Region.linear,Region.linear,previous]
    by_cases live : response (pulse p.1 p.2) d A 0=true
    · rw [here live]
    · cases hq : q p.1 p.2 <;> cases hv : v p.1 p.2 <;> simp [quiet,live]

theorem sparse_causal (q v : Nat → Field) (d A : Nat)
    (agree : ∀ (s : Nat) (y : Int), y+s<d → -y+s<d →
      response (pulse (A+s) y) d A 0=true → q (A+s) y=v (A+s) y) :
    response q d A 0=response v d A 0 := by
  let domain : Finset (Nat × Int) :=
    (Finset.Icc A (A+d) ×ˢ Finset.Icc (-(d:Int)) (d:Int)).filter
      (fun p => p.2+((p.1-A:Nat):Int)<d ∧ -p.2+((p.1-A:Nat):Int)<d)
  have same (f : Nat → Field) : response f d A 0=response (crop f domain) d A 0 := by
    apply Interior.causal
    intro s y l r
    have mem : (A+s,y)∈domain := by
      simp [domain]; omega
    simp only [crop,ite_eq_left mem]
  rw [same q,same v]
  apply finite_basis
  intro p hp
  rcases p with ⟨t,y⟩
  simp only [domain,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc] at hp
  have eqn := agree (t-A) y hp.2.1 hp.2.2
  rwa [show A+(t-A)=t by omega] at eqn

end Rule30Submission.Superpose
