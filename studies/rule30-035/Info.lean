import R034

namespace Rule30Submission.Info
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission.Collision Rule30Submission.SeedInvariant

/-- Distinct present rows reached after k ticks from occupied hull [-r,r].
Every such present row therefore has occupied hull [-r-k,r+k]. -/
abbrev Family (r k : Nat) := {u : Row // ∃ v : Row,Hull v (-(r:Int)) r ∧ evol v k=u}
abbrev Sites (r : Nat) := Fin (2*r-1)
def origin (r : Nat) (i : Sites r) : Int := 1-(r:Int)+i.val

/-- Each free ancestor site has its own freely chosen observation delay,
measured from the present row. All samples lie on its fastest eastern ray. -/
def read {r k : Nat} (delay : Sites r→Nat) (u : Family r k) (i : Sites r) :=
  evol u.val (delay i) (origin r i+k+delay i)

private theorem unique_seed {u v : Row} {r k : Nat} (hu : Hull u (-(r:Int)) r)
    (hv : Hull v (-(r:Int)) r) (same : evol u k=evol v k) : u=v := by
  funext x
  by_contra ne
  obtain ⟨q,_,obs⟩:=last_difference u v r (fun x gt=>(hu.2.2 _ (Or.inr gt)).trans
    (hv.2.2 _ (Or.inr gt)).symm) ⟨x,ne⟩
  exact (obs k).1 (congrFun same _)

/-- Each ancestor has a different present row even at arbitrarily deep k. -/
theorem size (r k : Nat) (pos : 0<r) : Nat.card (Family r k)=2^(2*r-1) := by
  let w : Genealogy.Bits 0:=fun i=>Fin.elim0 i
  let forward (v : Genealogy.ClockRows r 0 0 w) : Family r k:=⟨evol v.val k,v.val,v.property.1,rfl⟩
  have bijective : Function.Bijective forward := by
    constructor
    · intro u v eq
      exact Subtype.ext (unique_seed u.property.1 v.property.1 (congrArg Subtype.val eq))
    · intro u
      obtain ⟨v,hull,eq⟩:=u.property
      exact ⟨⟨v,hull,fun i=>Fin.elim0 i⟩,Subtype.ext eq⟩
  rw [←Nat.card_eq_of_bijective _ bijective]
  exact Genealogy.clock_count r 0 0 pos (by omega) w

/-- The fastest-ray samples at independently chosen times are a complete
system of independent bits. The time choices have no upper bound. -/
theorem basis (r k : Nat) (pos : 0<r) (delay : Sites r→Nat) :
    Function.Bijective (read (k:=k) delay) := by
  apply (Nat.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by rw [size _ _ pos]; simp [Sites]⟩
  intro U V word
  obtain ⟨u,hu,eqU⟩:=U.property
  obtain ⟨v,hv,eqV⟩:=V.property
  suffices u=v by exact Subtype.ext (eqU.symm.trans (this ▸ eqV))
  funext x
  by_contra ne
  obtain ⟨q,cap,obs⟩:=last_difference u v r (fun z gt=>(hu.2.2 _ (Or.inr gt)).trans
    (hv.2.2 _ (Or.inr gt)).symm) ⟨x,ne⟩
  have marked : u q≠v q := by simpa only [Nat.cast_zero,Int.add_zero,evol] using (obs 0).1
  have lower : -(r:Int)<q := by
    by_contra! before
    rcases lt_or_eq_of_le before with lt|eq
    · exact marked ((hu.2.2 _ (Or.inl lt)).trans (hv.2.2 _ (Or.inl lt)).symm)
    · exact marked (eq ▸ hu.1.trans hv.1.symm)
  have upper : q<(r:Int) := by
    by_contra! after
    exact marked ((show q=(r:Int) by omega) ▸ hu.2.1.trans hv.2.1.symm)
  let i : Sites r:=⟨(q+r-1).toNat,by omega⟩
  have same:=congrFun word i
  change evol U.val (delay i) _=evol V.val (delay i) _ at same
  rw [←eqU,←eqV,←CounterLift.shift,←CounterLift.shift,show origin r i=q by dsimp [origin,i]; omega,
    show q+(k:Int)+delay i=q+((k+delay i:Nat):Int) by omega] at same
  exact (obs (k+delay i)).1 same

/-- Retain the samples in S, with arbitrary prescribed values there. -/
abbrev Retained {r k : Nat} (delay : Sites r→Nat) (S : Finset (Sites r)) (bits : S→Bool) :=
  {u : Family r k // ∀ i : S, read delay u i.val=bits i}

/-- Every omitted sample doubles the number of distinct compatible present
rows. This holds for every target word, including the actual singleton's. -/
theorem omissions (r k : Nat) (pos : 0<r) (delay : Sites r→Nat) (S : Finset (Sites r)) (bits : S→Bool) :
    Nat.card (Retained (k:=k) delay S bits)=2^((2*r-1)-S.card) := by
  let rest (u : Retained (k:=k) delay S bits) (i : ↥(Sᶜ : Finset (Sites r))):=read delay u.val i.val
  have full:=basis r k pos delay
  have bijective : Function.Bijective rest := by
    constructor
    · intro u v same
      apply Subtype.ext
      apply full.1
      funext i
      by_cases on : i∈S
      · exact (u.property ⟨i,on⟩).trans (v.property ⟨i,on⟩).symm
      · exact congrFun same ⟨i,Finset.mem_compl.mpr on⟩
    · intro free
      let all_ (i : Sites r):=if h : i∈S then bits ⟨i,h⟩ else free ⟨i,Finset.mem_compl.mpr h⟩
      obtain ⟨u,match_⟩:=full.2 all_
      have chosen (i : S) : read delay u i.val=bits i := by
        rw [match_]; exact dite_eq_left i.property
      refine ⟨⟨u,chosen⟩,?_⟩
      funext i
      change read delay u i.val=free i
      rw [match_]; exact dite_eq_right (Finset.mem_compl.mp i.property)
  rw [Nat.card_eq_of_bijective _ bijective]
  simp [Sites]

/-- At zero delay the complete information interval is [k-r+1,k+r-1].
For k≥r it lies entirely to the east of the observer at zero. -/
theorem eastern (r k : Nat) (pos : 0<r) :
    Function.Bijective (fun (u : Family r k) (i : Sites r)=>u.val (origin r i+k)) := by
  have same : read (k:=k) (fun _ : Sites r=>0)=(fun (u : Family r k) i=>u.val (origin r i+k)) := by
    funext u i; simp only [read,Nat.cast_zero,Int.add_zero,evol]
  rw [←same]; exact basis r k pos _

/-- Intercept each ray at the center if it is still to the west. Otherwise
sample it in the present eastern row. These exact readings are independent. -/
theorem center_and_east (r k : Nat) (pos : 0<r) :
    Function.Bijective (fun (u : Family r k) (i : Sites r)=>
      if origin r i+k≤0 then evol u.val (-(origin r i+k)).toNat 0 else u.val (origin r i+k)) := by
  let delay (i : Sites r):=(-(origin r i+k)).toNat
  have sample (u : Family r k) (i : Sites r) : read delay u i=
      if origin r i+k≤0 then evol u.val (-(origin r i+k)).toNat 0 else u.val (origin r i+k) := by
    by_cases left_ : origin r i+k≤0
    · simp only [read,delay,ite_eq_left left_,show origin r i+k+((-(origin r i+k)).toNat:Int)=0 by omega]
    · simp only [read,delay,ite_eq_right left_,Int.toNat_of_nonpos (by omega : -(origin r i+k)≤0),
        Nat.cast_zero,Int.add_zero,evol]
  simpa only [show read (k:=k) delay=_ by exact funext fun u=>funext (sample u)] using basis r k pos delay

/-- Omitting even one designated ray permits a different present bit at
that ray's present site, while every other reading matches the singleton
at its own chosen age. This includes observations at arbitrarily late ticks. -/
theorem singleton_omission (r k : Nat) (pos : 0<r) (delay : Sites r→Nat) (j : Sites r) :
    ∃ u : Family r k, u.val (origin r j+k)≠cell (r+k) (origin r j+k) ∧
      ∀ i : Sites r,i≠j → read delay u i=cell (r+k+delay i) (origin r i+k+delay i) := by
  let plan (i : Sites r) := if i=j then 0 else delay i
  let bits (i : Sites r) := if i=j then !cell (r+k) (origin r j+k)
    else cell (r+k+delay i) (origin r i+k+delay i)
  obtain ⟨u,data⟩:=(basis r k pos plan).2 bits
  refine ⟨u,?_,?_⟩
  · have changed:=congrFun data j
    simp only [read,plan,bits,ite_eq_left rfl,Nat.cast_zero,Int.add_zero,evol] at changed
    rw [changed]
    exact (by decide : ∀ b : Bool,(!b)≠b) _
  · intro i miss
    simpa only [read,plan,bits,ite_eq_right miss] using congrFun data i

end Rule30Submission.Info
