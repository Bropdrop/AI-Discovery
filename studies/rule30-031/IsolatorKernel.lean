import IsolatorDegree

namespace Rule30Submission.IsolatorKernel
open Polynomial Rule30Submission.IsolatorTrace

/-- A coefficient of the input polynomial selects the filter of that width. -/
noncomputable def combine (p : F[X]) : F[X] :=
  p.sum (fun n a => C a*rev n)

noncomputable def generator : F[X] := X^3+X

private theorem linear (p q : F[X]) : combine (p+q)=combine p+combine q := by
  apply sum_add_index <;> intros <;> simp [add_mul]

private theorem mono (n : Nat) (c : F) : combine (monomial n c)=C c*rev n :=
  sum_monomial_index _ _ (by simp)

private theorem mono' (n : Nat) (c : F) : combine (C c*X^n)=C c*rev n := by
  rw [C_mul_X_pow_eq_monomial,mono]

private theorem const (c : F) : combine (C c)=0 := by simpa [rev] using mono' 0 c

/-- The cubic is invisible and multiplication by it only multiplies the
    output by z²(1+z), where z is the backwards time shift. -/
theorem action (p : F[X]) :
    combine (generator*p)=(X^2*(1+X))*combine p := by
  induction p using Polynomial.induction_on' with
  | add p q ih jh => rw [mul_add,linear,ih,jh,linear]; ring
  | monomial n c =>
    rw [←C_mul_X_pow_eq_monomial]
    have h : generator*(C c*X^n)=C c*X^(n+3)+C c*X^(n+1) := by
      unfold generator; ring
    rw [h,linear,mono',mono',mono',←mul_add,IsolatorDegree.cubic]; ring

private theorem invisible (q : F[X]) : combine (q.comp generator)=0 := by
  induction q using Polynomial.induction_on with
  | C c => simpa only [C_comp] using const c
  | add p q ih jh => rw [add_comp,linear,ih,jh,add_zero]
  | monomial n a ih =>
    simp only [mul_comp,C_comp,pow_comp,X_comp] at ih ⊢
    rw [show C a*generator^(n+1)=generator*(C a*generator^n) by ring,action,ih,mul_zero]

private theorem top_combine (p : F[X]) :
    (combine p).coeff p.natDegree=p.leadingCoeff*(rev p.natDegree).coeff p.natDegree := by
  unfold combine
  rw [coeff_sum]
  unfold Polynomial.sum
  rw [Finset.sum_eq_single p.natDegree]
  · simp [coeff_C_mul]
  · intro n hn ne
    have b := le_natDegree_of_ne_zero (mem_support_iff.mp hn)
    have nb:=degree_bound n
    have z := coeff_eq_zero_of_natDegree_lt (by omega : (rev n).natDegree<p.natDegree)
    simp [coeff_C_mul,z]
  · intro h
    have z : p.coeff p.natDegree=0 := by simpa [mem_support_iff] using h
    simp [z]

private theorem monic_generator : generator.Monic := monic_X_pow_add (by simp)
private theorem degree_generator : generator.natDegree=3 := by
  exact (natDegree_add_eq_left_of_natDegree_lt (by simp)).trans (natDegree_X_pow 3)

/-- Exact kernel on all finite co-terminal width combinations, including the
    null filter of width zero. -/
theorem kernel (p : F[X]) : combine p=0 ↔ ∃ q : F[X],p=q.comp generator := by
  refine ⟨?_,fun ⟨q,e⟩=>e ▸ invisible q⟩
  intro silent
  induction h : p.natDegree using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases base : n=0
    · have e:=eq_C_of_natDegree_eq_zero (h.trans base)
      exact ⟨C (p.coeff 0),by simpa using e⟩
    have pn : p≠0 := by intro z; simp [z] at h; omega
    have lc : p.leadingCoeff=1 := (by decide : ∀ a:F,a≠0 → a=1) _ (leadingCoeff_ne_zero.mpr pn)
    have t:=top_combine p
    rw [silent,coeff_zero,lc,one_mul,h,top] at t
    have dv : n%3=0 := by by_contra e; simp [e] at t
    let k:=n/3
    have kn : 3*k=n := by dsimp [k]; omega
    have gn : (generator^k).natDegree=n := by rw [natDegree_pow,degree_generator]; omega
    have glc := monic_generator.pow k
    have neq : generator^k≠0 := glc.ne_zero
    have less : (p-generator^k).degree < p.degree := degree_sub_lt_left
      (by rw [degree_eq_natDegree pn,degree_eq_natDegree neq,h,gn]) pn (lc.trans glc.leadingCoeff.symm)
    have van : combine (p-generator^k)=0 := by
      have e:=invisible (X^k:F[X])
      simp only [pow_comp,X_comp] at e
      rw [CharTwo.sub_eq_add,linear,silent,e,add_zero]
    by_cases z : p-generator^k=0
    · refine ⟨X^k,?_⟩; rw [pow_comp,X_comp]; exact sub_eq_zero.mp z
    obtain ⟨q,qe⟩:=ih _ (by simpa only [←h] using natDegree_lt_natDegree z less) _ van rfl
    refine ⟨q+X^k,?_⟩
    rw [add_comp,←qe,pow_comp,X_comp,sub_add_cancel]

/-- The generator has degree three, so the bounded-width kernel is precisely
    the freely chosen polynomial of degree at most floor(N/3). -/
theorem bounded_kernel (N : Nat) (p : F[X]) :
    p.natDegree≤N ∧ combine p=0 ↔
      ∃ q : F[X], q.natDegree≤N/3 ∧ p=q.comp generator := by
  constructor
  · rintro ⟨h,k⟩
    obtain ⟨q,rfl⟩:=(kernel p).mp k
    rw [natDegree_comp,degree_generator] at h
    exact ⟨q,by omega,rfl⟩
  · rintro ⟨q,h,rfl⟩
    exact ⟨by rw [natDegree_comp,degree_generator]; omega,invisible q⟩

theorem parameter_unique (a b : F[X]) (e : a.comp generator=b.comp generator) : a=b := by
  have z : (a-b).comp generator=0 := by rw [sub_comp,e,sub_self]
  have d:=congrArg natDegree z
  rw [natDegree_comp,degree_generator,natDegree_zero] at d
  have c := eq_C_of_natDegree_eq_zero (by omega : (a-b).natDegree=0)
  rw [c,C_comp] at z
  exact sub_eq_zero.mp (c.trans z)

end Rule30Submission.IsolatorKernel
