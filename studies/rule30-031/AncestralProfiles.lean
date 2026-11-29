import AncestralFront

namespace Rule30Submission.AncestralProfiles
open Ruliology.CellularAutomata Rule30Jen Rule30Diagonals Rule30LeftReset Rule30LeftUnbounded
open Rule30Submission.SourceMemory Rule30Submission.SourceDecoder

/-- The actual quadratic emission on western depth h at absolute age t. -/
def bond (h t : Nat) := Q t ((h:Int)-t)

private theorem product (h t : Nat) : bond h t=(D h t && D (h+1) t) := by
  simp only [bond,Q,D,show (h:Int)-t+1=(h+1:Nat)- (t:Int) by omega]

private theorem recover_at (h t : Nat) :
    D (h+1) t =
      if D (h+2) t then bond (h+1) t else
      if D (h+3) t then !(bond (h+3) (t+1)) else xor (bond h t) (bond (h+2) (t+1)) := by
  let x : Int := (h+1:Nat)-(t:Int)
  have eqn:=decode_cell cell (by intro _ _; rfl) t x
  unfold recover at eqn
  have curr (v : Nat) (i : Int) (e : i=(v:Int)-t) : emission cell t i=bond v t := by rw [e]; rfl
  have next (v : Nat) (i : Int) (e : i=(v:Int)-(t+1:Nat)) :
      emission cell (t+1) i=bond v (t+1) := by rw [e]; rfl
  rw [curr (h+1) x rfl,next (h+3) (x+1) (by dsimp [x]; omega),
      curr h (x-1) (by dsimp [x]; omega),next (h+2) x (by dsimp [x]; omega),
      show x+1=(h+2:Nat)-(t:Int) by dsimp [x]; omega,
      show x+2=(h+3:Nat)-(t:Int) by dsimp [x]; omega] at eqn
  exact eqn.symm

private theorem previous (L h : Nat) (common : ∀ j,EvPer (bond j) L)
    (a : EvPer (D (h+1)) L) (b : EvPer (D (h+2)) L) : EvPer (D h) L := by
  cases h with
  | zero => exact D_zero_evper _
  | succ h =>
    obtain ⟨A,hA⟩:=a
    obtain ⟨B,hB⟩:=b
    obtain ⟨C,hC⟩:=common h
    obtain ⟨E,hE⟩:=common (h+1)
    obtain ⟨F,hF⟩:=common (h+2)
    obtain ⟨G,hG⟩:=common (h+3)
    refine ⟨A+B+C+E+F+G,?_⟩
    intro t ht
    rw [recover_at h (t+L),recover_at h t,show t+L+1=t+1+L by omega,
        hA t (by omega),hB t (by omega),hC t (by omega),hE t (by omega),
        hF (t+1) (by omega),hG (t+1) (by omega)]

private theorem descend (L h k : Nat) (common : ∀ j,EvPer (bond j) L)
    (a : EvPer (D (h+k)) L) (b : EvPer (D (h+k+1)) L) : EvPer (D h) L := by
  induction k with
  | zero => exact a
  | succ k => rename_i ih; exact ih (previous L (h+k) common a b) a

/-- There is no common temporal period for all moving quadratic-source
    profiles, even when each depth may have its own arbitrary transient.
    Deep eventually black cells supply anchors for the two-snapshot decoder. -/
theorem no_common (L : Nat) (pos : 0<L) : ¬∀ j,EvPer (bond j) L := by
  intro common
  obtain ⟨h,_,bad⟩:=D_period_unbounded L pos
  obtain ⟨j,far,T,black⟩:=D_infinitely_many_black h
  let k:=j-1-h
  have depth : h+k+1=j := by dsimp [k]; omega
  have anchor : EvPer (D (h+k+1)) L :=
    ⟨T,fun t ht=>by rw [depth,black t ht,black (t+L) (by omega)]⟩
  obtain ⟨U,atBond⟩:=common (h+k)
  have neighbor : EvPer (D (h+k)) L := by
    refine ⟨max T U,?_⟩
    intro t ht
    have e:=atBond t (by omega)
    simpa only [product,depth,black t (by omega),black (t+L) (by omega),Bool.and_true] using e
  exact bad (descend L h k common neighbor anchor)

private theorem small (j K : Nat) (cap : j<K) : EvPer (bond j) (2^K) := by
  have one:=Rule30LeftUnbounded.EvPer.of_dvd (D_periodic j) (pow_dvd_pow 2 (by omega : j≤K))
  have two:=Rule30LeftUnbounded.EvPer.of_dvd (D_periodic (j+1)) (pow_dvd_pow 2 (by omega : j+1≤K))
  obtain ⟨S,a⟩:=one
  obtain ⟨T,b⟩:=two
  exact ⟨max S T,fun t ht=>by rw [product,product,a t (by omega),b t (by omega)]⟩

private theorem inherit_period (u v : Nat→Bool) (P L : Nat) (prev : EvPer u L)
    (eqn : ∃ U, ∀ t≥U, v (t+P)=u t) : EvPer v L := by
  obtain ⟨S,hs⟩:=prev
  obtain ⟨U,hu⟩:=eqn
  refine ⟨S+U+P,?_⟩
  intro t ht
  rw [show t+L=(t-P+L)+P by omega,hu _ (by omega),hs _ (by omega),←hu (t-P) (by omega),
    Nat.sub_add_cancel (by omega)]

/-- For each *fixed* lag P and every depth cutoff H, one deeper western line
    carries differences at arbitrarily late times. At the older time t this
    bond is at x=h−t, so its newer depth at age t+P is h+P. -/
theorem recurrent (P H : Nat) (pos : 0<P) :
    ∃ h≥H,∀ T,∃ t≥T,AncestralFront.delta P t ((h:Int)-t)=true := by
  by_contra! absent
  have match_ (h : Nat) (high : H≤h) : ∃ T,∀ t≥T,bond (h+P) (t+P)=bond h t := by
    obtain ⟨T,hT⟩:=absent h high
    refine ⟨T,fun t ht=>?_⟩
    have eqn:=hT t ht
    change xor (Q (t+P) ((h:Int)-t)) (Q t ((h:Int)-t)) ≠ true at eqn
    unfold bond
    rw [show ((h+P:Nat):Int)-(t+P:Nat)=(h:Int)-t by omega]
    exact (by decide : ∀ a b : Bool,xor a b≠true → a=b) _ _ eqn
  apply no_common (2^(H+P)) (Nat.two_pow_pos _)
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases early : j<H+P
    · exact small j (H+P) early
    · have join : j-P+P=j := by omega
      have old:=ih (j-P) (by omega)
      exact join ▸ inherit_period _ _ _ _ old (match_ (j-P) (by omega))

/-- At that one fixed depth the difference fires throughout one full phase
    progression. The step is explicit; the initial age can be arbitrarily late. -/
theorem phase (P H : Nat) (pos : 0<P) :
    ∃ h≥H,∀ T,∃ t₀≥T,∀ n : Nat,
      let t:=t₀+n*2^(h+P+1)
      AncestralFront.delta P t ((h:Int)-t)=true := by
  obtain ⟨h,high,fires⟩:=recurrent P H pos
  let L:=2^(h+P+1)
  obtain ⟨S,s⟩:=small h (h+P+1) (by omega)
  obtain ⟨U,u⟩:=small (h+P) (h+P+1) (by omega)
  let f (t : Nat):=AncestralFront.delta P t ((h:Int)-t)
  have form (t : Nat) : f t=xor (bond (h+P) (t+P)) (bond h t) := by
    simp only [f,AncestralFront.delta,bond,show ((h+P:Nat):Int)-(t+P:Nat)=(h:Int)-t by omega]
  have period (t : Nat) (late : max S U≤t) : f (t+L)=f t := by
    rw [form,form,show t+L+P=t+P+L by omega,u (t+P) (by omega),s t (by omega)]
  refine ⟨h,high,?_⟩
  intro T
  obtain ⟨t₀,late,on⟩:=fires (max T (max S U))
  refine ⟨t₀,by omega,?_⟩
  intro n
  change f (t₀+n*L)=true
  rw [periodic_iter period n t₀ (by omega)]
  exact on

end Rule30Submission.AncestralProfiles
