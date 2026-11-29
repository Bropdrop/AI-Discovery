import Observer

namespace Rule30Submission.JointTaps
open Ruliology.CellularAutomata Rule30Jen

/-- Move agreement of a bounded input window left one tick at a time.
    Equality of the periodic outputs resolves the one missing input bit. -/
private theorem backward (k : Nat) (g : Bool → (Fin k→Bool) → Bool) (h : Nat→Bool)
    (inj : ∀ v, Function.Injective (fun x=>g x v)) (T lag : Nat)
    (output : ∀ t≥T,g (h (t+lag)) (fun i=>h (t+lag+1+i.val))=
                       g (h t) (fun i=>h (t+1+i.val)))
    (a : Nat) (win : ∀ i≤k,h (a+lag+i)=h (a+i))
    (l : Nat) (bound : T+l≤a) : ∀ i≤k,h (a-l+lag+i)=h (a-l+i) := by
  induction l with
  | zero => simpa using win
  | succ l ih =>
    have prev := ih (by omega)
    let t := a-(l+1)
    have next : t+1=a-l := by dsimp [t]; omega
    change ∀ i≤k,h (t+lag+i)=h (t+i)
    intro i hi
    cases i with
    | zero =>
      simp only [Nat.add_zero]
      have e := output t (by dsimp [t]; omega)
      have tail : (fun i : Fin k=>h (t+lag+1+i.val))=(fun i=>h (t+1+i.val)) := by
        funext i
        rw [show t+lag+1=t+1+lag by omega,next]
        exact prev i.val (Nat.le_of_lt i.isLt)
      rw [tail] at e
      exact inj _ e
    | succ i =>
      rw [show t+lag+(i+1)=(a-l)+lag+i by omega,show t+(i+1)=a-l+i by omega]
      exact prev i (by omega)

/-- Any fixed Boolean code permutive in its earliest bit reflects eventual
    periodicity. Its finite future window may enter completely nonlinearly. -/
theorem earliest (k : Nat) (g : Bool → (Fin k→Bool) → Bool) (h : Nat→Bool)
    (inj : ∀ v, Function.Injective (fun x=>g x v)) :
    EventuallyPeriodic (fun t=>g (h t) (fun i=>h (t+1+i.val))) → EventuallyPeriodic h := by
  classical
  rintro ⟨T,P,hp,per⟩
  by_contra bad
  let B := Fintype.card (Fin (k+1)→Bool)
  have failures (d : Fin B) : ∃ t≥T,h (t+(d.val+1)*P)≠h t := by
    by_contra! agree
    exact bad ⟨T,(d.val+1)*P,Nat.mul_pos (by omega) hp,agree⟩
  choose f late miss using failures
  let U := Finset.univ.sup f
  let window (i : Fin (B+1)) (j : Fin (k+1)) := h (U+i.val*P+j.val)
  obtain ⟨a,b,neq,eqn⟩:=Fintype.exists_ne_map_eq_of_card_lt window (by simp [B])
  obtain ⟨i,j,lt,eqn⟩ : ∃ i j : Fin (B+1),i.val<j.val ∧ window i=window j := by
    rcases lt_or_gt_of_ne neq with e|e
    · exact ⟨a,b,e,eqn⟩
    · exact ⟨b,a,e,eqn.symm⟩
  let d : Fin B := ⟨j.val-i.val-1,by omega⟩
  let base := U+i.val*P
  let lag := (d.val+1)*P
  have plan : i.val+(d.val+1)=j.val := by dsimp [d]; omega
  have align : base+lag=U+j.val*P := by dsimp [base,lag]; rw [Nat.add_assoc,←Nat.add_mul,plan]
  have win (p : Nat) (small : p≤k) : h (base+lag+p)=h (base+p) := by
    rw [align]; exact congrFun eqn.symm ⟨p,by omega⟩
  have big : f d≤base := (Finset.le_sup (f:=f) (Finset.mem_univ d)).trans (Nat.le_add_right _ _)
  let y (t : Nat) := g (h t) (fun i : Fin k=>h (t+1+i.val))
  have drive (t : Nat) (ht : T≤t) : y (t+lag)=y t :=
    periodic_mul (f:=y) per (d.val+1) t ht
  have bck := backward k g h inj T lag drive base win
    (base-f d) (by have := late d; omega) 0 (Nat.zero_le _)
  rw [show base-(base-f d)=f d by omega,Nat.add_zero,Nat.add_zero] at bck
  exact miss d bck

theorem xor_earliest (k : Nat) (taps : List (Fin k)) (h : Nat→Bool) :
    EventuallyPeriodic (fun t=>xor (h t) ((taps.map (fun i=>h (t+1+i.val))).foldr xor false)) →
      EventuallyPeriodic h := by
  apply earliest k (fun x v=>xor x ((taps.map v).foldr xor false)) h
  intro v x y eqn
  exact (by decide : ∀ a b c : Bool, xor a c=xor b c → a=b) _ _ _ eqn

def highestRead (r : Nat) (F : (Fin r→Bool)→Bool→Bool) (b : Nat→Bool) (t : Nat) :=
  F (fun i=>b (t+i.val)) (b (t+r))

/-- The official right-permutive sliding-code argument in the native
    EventuallyPeriodic interface; no equivalents-library import is needed. -/
theorem highest {r : Nat} {F : (Fin r→Bool)→Bool→Bool}
    (permutive : ∀ w,F w true≠F w false) (b : Nat→Bool)
    (ep : EventuallyPeriodic (highestRead r F b)) : EventuallyPeriodic b := by
  obtain ⟨T,P,pos,same⟩ := ep
  obtain ⟨i,j,lt,eqn⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem
    (f:=fun n : Nat=>fun k : Fin r=>b (T+n*P+k.val)) (fun _=>Set.mem_univ _)
  let A := T+i*P
  let D := (j-i)*P
  have relation : A+D=T+j*P := by dsimp [A,D]; rw [Nat.add_assoc,←Nat.add_mul,show i+(j-i)=j by omega]
  have dpos : 0<D := Nat.mul_pos (by omega) pos
  have drive (n : Nat) : highestRead r F b (A+n+D)=highestRead r F b (A+n) :=
    periodic_mul same (j-i) _ (by dsimp [A]; omega)
  have inj (w : Fin r→Bool) (u v : Bool) (h : F w u=F w v) : u=v := by
    cases u <;> cases v
    · rfl
    · exact (permutive w h.symm).elim
    · exact (permutive w h).elim
    · rfl
  have copy (n : Nat) : b (A+n+D)=b (A+n) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases low : n<r
      · have e := congrFun eqn ⟨n,low⟩
        change b (A+n)=b (T+j*P+n) at e
        simpa only [←relation,show A+D+n=A+n+D by omega] using e.symm
      · obtain ⟨k,rfl⟩ : ∃k,n=k+r := ⟨n-r,by omega⟩
        have e := drive k
        unfold highestRead at e
        have w : (fun a : Fin r=>b (A+k+D+a.val))=(fun a : Fin r=>b (A+k+a.val)) := by
          funext a
          simpa only [show A+(k+a.val)+D=A+k+D+a.val by omega,Nat.add_assoc] using
            ih (k+a.val) (by omega)
        rw [w] at e
        simpa only [show A+(k+r)+D=A+k+D+r by omega,Nat.add_assoc] using inj _ _ _ e
  refine ⟨A,D,dpos,?_⟩
  intro t ht
  simpa only [show A+(t-A)=t by omega] using copy (t-A)

theorem highest_signal (x : Int) (cper : EventuallyPeriodic (fun t=>cell t x)) (r : Nat)
    (F : (Fin r→Bool)→Bool→Bool) (hf : ∀ w,F w true≠F w false) :
    ¬ EventuallyPeriodic (highestRead r F (Observer.signal cell x)) :=
  fun ep=>Observer.no_cancellation x cper (highest hf _ ep)

theorem highest_block (x : Int) (cper : EventuallyPeriodic (fun t=>cell t x)) (r : Nat)
    (F : (Fin r→Bool)→Bool→Bool) (hf : ∀ w,F w true≠F w false) :
    ¬ EventuallyPeriodic (highestRead r F (Observer.compressed cell x)) :=
  fun ep=>Observer.compressed_nonperiodic x cper (highest hf _ ep)

end Rule30Submission.JointTaps
