import R033

namespace Rule30Submission.Genealogy
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission.Collision Rule30Submission.SeedInvariant

abbrev Bits (n : Nat) := Fin n → Bool
abbrev ClockRows (r k m : Nat) (w : Bits m) :=
  {v : Row // Hull v (-(r:Int)) r ∧ ∀ i : Fin m,evol v (k+i.val) 0=w i}
private abbrev Code (r k m : Nat) := Bits k × Bits (r-(k+m)) × Bits (r-1)

private def encode (r k m : Nat) (w : Bits m) (u : ClockRows r k m w) : Code r k m :=
  (fun i=>evol u.val i.val 0,fun i=>evol u.val (k+m+i.val) 0,fun i=>u.val ((i.val+1:Nat):Int))

private def eastern (r : Nat) (east : Bits (r-1)) (x : Int) :=
  if x=r then true else if h : 1≤x ∧ x<r then east ⟨(x-1).toNat,by omega⟩ else false

private def seedFor (r : Nat) (e : Bits (r-1)) (clock : Nat→Bool) (x : Int) :=
  if x≤ -(r:Int) then decide (x= -(r:Int)) else conf (eastern r e) clock x

private theorem reads (r : Nat) (pos : 0<r) (e : Bits (r-1)) (c : Nat→Bool) :
    Hull (seedFor r e c) (-(r:Int)) r ∧
    (∀ t,t<r → evol (seedFor r e c) t 0=c t) ∧
    ∀ i : Fin (r-1),seedFor r e c ((i.val+1:Nat):Int)=e i := by
  have east (x : Int) (hx : 1≤x) : seedFor r e c x=eastern r e x := by
    rw [seedFor,ite_eq_right (by omega : ¬x≤ -(r:Int))]
    exact (realize _ _).1 x hx
  constructor
  · refine ⟨by simp [seedFor],?_,?_⟩
    · rw [east _ (by omega)]; simp [eastern]
    · intro x outside
      rcases outside with lo|hi
      · simp only [seedFor,ite_eq_left (by omega : x≤ -(r:Int)),
          decide_eq_false (by omega : x≠ -(r:Int))]
      · rw [east _ (by omega)]
        simp only [eastern,ite_eq_right (by omega : x≠r),
          dite_eq_right (by omega : ¬(1≤x ∧ x<r))]
  constructor
  · intro t small
    rw [←(realize (eastern r e) c).2 t]
    exact CounterLift.light _ _ t 0 (fun x lo hi=>ite_eq_right (by omega))
  · intro i
    rw [east _ (by omega)]
    have cap:=i.isLt
    simp only [eastern,ite_eq_right (by omega : ((i.val+1:Nat):Int)≠r),
      dite_eq_left (by omega : 1≤((i.val+1:Nat):Int) ∧ ((i.val+1:Nat):Int)<r)]
    exact congrArg e (Fin.ext (by change ((((i.val+1:Nat):Int)-1).toNat)=i.val; omega))

private theorem fixed_clock (r k m : Nat) (pos : 0<r) (room : k+m≤r) (w : Bits m) :
    Function.Bijective (encode r k m w) := by
  constructor
  · intro u v eq
    have pre (i : Fin k) :=congrFun (congrArg Prod.fst eq) i
    have post (i : Fin (r-(k+m))) :=congrFun (congrArg (fun z=>z.2.1) eq) i
    have end_ (i : Fin (r-1)) :=congrFun (congrArg (fun z=>z.2.2) eq) i
    have time_ (t : Nat) (small : t<r) : evol u.val t 0=evol v.val t 0 := by
      by_cases lo : t<k
      · exact pre ⟨t,lo⟩
      by_cases mid : t<k+m
      · let i:Fin m:=⟨t-k,by omega⟩
        have meet :=(u.property.2 i).trans (v.property.2 i).symm
        rwa [show k+i.val=t by dsimp [i]; omega] at meet
      · let i:Fin (r-(k+m)):=⟨t-(k+m),by omega⟩
        have rd : evol u.val (k+m+i.val) 0=evol v.val (k+m+i.val) 0:=post i
        rwa [show k+m+i.val=t by dsimp [i]; omega] at rd
    have right_ (x : Int) (after_ : 0<x) : u.val x=v.val x := by
      rcases lt_trichotomy x (r:Int) with lt|rfl|gt
      · let i:Fin (r-1):=⟨(x-1).toNat,by omega⟩
        have rd : u.val ((i.val+1:Nat):Int)=v.val ((i.val+1:Nat):Int):=end_ i
        rwa [show ((i.val+1:Nat):Int)=x by dsimp [i]; omega] at rd
      · exact u.property.1.2.1.trans v.property.1.2.1.symm
      · exact (u.property.1.2.2 _ (Or.inr gt)).trans (v.property.1.2.2 _ (Or.inr gt)).symm
    apply Subtype.ext
    funext x
    by_contra neq
    obtain ⟨q,west,seen⟩:=last_difference u.val v.val 0 right_ ⟨x,neq⟩
    have split : u.val q≠v.val q := by simpa only [Nat.cast_zero,Int.add_zero,evol] using (seen 0).1
    have low : -(r:Int)<q := by
      by_contra! below
      rcases lt_or_eq_of_le below with far|rfl
      · exact split ((u.property.1.2.2 _ (Or.inl far)).trans (v.property.1.2.2 _ (Or.inl far)).symm)
      · exact split (u.property.1.1.trans v.property.1.1.symm)
    have tick:= (seen (-q).toNat).1
    rw [show q+((-q).toNat:Int)=0 by omega] at tick
    exact tick (time_ _ (by omega))
  · rintro ⟨pre,post,e⟩
    let c (t : Nat) := if l : t<k then pre ⟨t,l⟩ else if b : t<k+m then w ⟨t-k,by omega⟩
      else if h : t<r then post ⟨t-(k+m),by omega⟩ else false
    obtain ⟨hull,time_,east⟩:=reads r pos e c
    have mid (i : Fin m) : c (k+i.val)=w i := by
      have cap:=i.isLt
      simp only [c,dite_eq_right (by omega : ¬k+i.val<k),
        dite_eq_left (by omega : k+i.val<k+m)]
      exact congrArg w (Fin.ext (by change k+i.val-k=i.val; omega))
    let u : ClockRows r k m w:=⟨seedFor r e c,hull,fun i=>(time_ _ (by have := i.isLt;omega)).trans (mid i)⟩
    refine ⟨u,Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · funext i
      change evol (seedFor r e c) i.val 0=_
      rw [time_ _ (by have := i.isLt; omega)]
      exact dite_eq_left i.isLt
    · funext i
      have cap:=i.isLt
      change evol (seedFor r e c) (k+m+i.val) 0=_
      rw [time_ _ (by omega)]
      simp only [c,dite_eq_right (by omega : ¬k+m+i.val<k),
        dite_eq_right (by omega : ¬k+m+i.val<k+m),
        dite_eq_left (by omega : k+m+i.val<r)]
      exact congrArg post (Fin.ext (by change k+m+i.val-(k+m)=i.val; omega))
    · funext i; exact east i

/-- In a prescribed occupied centered hull, m center observations remove
exactly m independent bits, even for a delayed observation window. -/
theorem clock_count (r k m : Nat) (pos : 0<r) (room : k+m≤r) (w : Bits m) :
    Nat.card (ClockRows r k m w)=2^(2*r-1-m) := by
  rw [Nat.card_congr (Equiv.ofBijective _ (fixed_clock r k m pos room w))]
  simp only [Code,Bits,Nat.card_prod,Nat.card_fun,Nat.card_fin, show Nat.card Bool=2 by simp]
  rw [←pow_add,←pow_add]
  congr 1
  omega

/-- k genuine finite predecessor ticks end at the present candidate row.
The center conditions are observations of the present row's own future. -/
abbrev Present (A k m : Nat) (w : Bits m) :=
  {u : Row // Hull u (-(A:Int)) A ∧ (∀ i : Fin m,evol u i.val 0=w i) ∧
    ∃ v : Row,CounterLift.Bounded v ∧ evol v k=u}

private theorem point {u : Row} {l r x : Int} (box : Hull u l r) (on : u x=true) : l≤x ∧ x≤r := by
  by_contra! out
  have no:=box.2.2 x (by omega)
  rw [on] at no
  contradiction

private theorem shrink {v : Row} {A k : Nat} (bounded : CounterLift.Bounded v)
    (end_ : Hull (evol v k) (-(A:Int)) A) : k≤A ∧ Hull v (-((A-k:Nat):Int)) (A-k:Nat) := by
  obtain ⟨R,bound⟩:=bounded
  have live : ∃ x,v x=true := by
    by_contra! empty
    have dead (t : Nat) (x : Int) : evol v t x=false := by
      induction t generalizing x with
      | zero => simpa [evol] using empty x
      | succ t ih => simp only [evol,ih]; rfl
    exact Bool.false_ne_true ((dead k _).symm.trans end_.1)
  have bounds (x : Int) (on : v x=true) : -(R:Int)≤x ∧ x≤R := by
    by_contra! out
    have no:=bound x (by omega); rw [on] at no; contradiction
  obtain ⟨l,west,lo⟩:=Int.exists_least_of_bdd ⟨-(R:Int),fun x on=>(bounds x on).1⟩ live
  obtain ⟨r,east,hi⟩:=Int.exists_greatest_of_bdd ⟨(R:Int),fun x on=>(bounds x on).2⟩ live
  have old : Hull v l r := by
    refine ⟨west,east,fun x miss=>?_⟩
    cases on:v x with
    | false => rfl
    | true => have a:=lo x on; have b:=hi x on; omega
  have future:=edges v l r old k
  have lowA:=point end_ future.1
  have lowL:=point future end_.1
  have highA:=point end_ future.2.1
  have highR:=point future end_.2.1
  have order:=lo r east
  refine ⟨by omega,?_⟩
  rw [show (-((A-k:Nat):Int))=l by omega,show ((A-k:Nat):Int)=r by omega]
  exact old

private def advance (A k m : Nat) (cap : k≤A) (w : Bits m) (v : ClockRows (A-k) k m w) :
    Present A k m w := by
  refine ⟨evol v.val k,?_,fun i=>?_,v.val,⟨A-k,v.property.1.2.2⟩,rfl⟩
  · simpa only [show -((A-k:Nat):Int)-k= -(A:Int) by omega,show ((A-k:Nat):Int)+k=A by omega]
      using edges v.val _ _ v.property.1 k
  · rw [←CounterLift.shift]
    exact v.property.2 i

private theorem advances (A k m : Nat) (cap : k≤A) (w : Bits m) :
    Function.Bijective (advance A k m cap w) := by
  constructor
  · intro u v eq
    apply Subtype.ext
    funext x
    by_contra split
    have ea (x : Int) (hi : ((A-k:Nat):Int)<x) : u.val x=v.val x :=
      (u.property.1.2.2 _ (Or.inr hi)).trans (v.property.1.2.2 _ (Or.inr hi)).symm
    obtain ⟨q,_,obs⟩:=last_difference _ _ _ ea ⟨x,split⟩
    exact (obs k).1 (congrFun (congrArg Subtype.val eq) _)
  · intro u
    obtain ⟨v,b,present⟩:=u.property.2.2
    have end_:=u.property.1
    rw [←present] at end_
    refine ⟨⟨v,(shrink b end_).2,fun i=>?_⟩,Subtype.ext present⟩
    rw [CounterLift.shift,present]
    exact u.property.2.1 i

/-- Exact number of matching present rows with k finite ancestors on any
prescribed m-tick center word in the separated regime. -/
theorem ancestor_count (A k m : Nat) (positive : 0<A) (room : 2*k+m≤A) (w : Bits m) :
    Nat.card (Present A k m w)=2^(2*A-2*k-1-m) := by
  rw [←Nat.card_congr (Equiv.ofBijective _ (advances A k m (by omega) w)),
    clock_count _ _ _ (by omega) (by omega)]
  congr 1; omega

/-- Conditioning on the m center bits leaves the same exact fraction 4^(-k)
of rows with k-step finite ancestry as when m=0. -/
theorem fraction (A k m : Nat) (positive : 0<A) (room : 2*k+m≤A) (w : Bits m) :
    4^k*Nat.card (Present A k m w)=Nat.card (ClockRows A 0 m w) := by
  rw [ancestor_count A k m positive room,clock_count A 0 m positive (by omega),
    show (4:Nat)=2^2 by decide,←pow_mul,←pow_add]
  congr 1; omega

/-- At depth A the only survivor in hull [-A,A] is the actual singleton
row. This regime is separate from the fraction theorem. -/
theorem saturation (A : Nat) (u : Row) (box : Hull u (-(A:Int)) A) :
    (∃ v,CounterLift.Bounded v ∧ evol v A=u) ↔ u=cell A := by
  constructor
  · rintro ⟨v,finite,present⟩
    have zero : Hull v 0 0 := by
      simpa using (shrink finite (show Hull (evol v A) (-(A:Int)) A from present ▸ box)).2
    have only : v=one 0 := by
      funext x
      by_cases at0 : x=0
      · subst x; simpa [one] using zero.1
      · simp only [one,decide_eq_false at0]; exact zero.2.2 _ (by omega)
    rw [←present,only]
    funext x
    simpa using translate 0 A x
  · rintro rfl
    exact ⟨one 0,⟨0,fun x out=>by simp [one,show x≠0 by omega]⟩,funext fun x=>by simpa using translate 0 A x⟩

/-- A sharp finite boundary control, just outside 2k+m ≤ A. For A=2,
k=1, m=1 every one-step ancestor would have occupied sites -1 and 1,
forcing the present center white. -/
theorem first_failure : IsEmpty (Present 2 1 1 (fun _=>true)) := by
  constructor
  intro present
  obtain ⟨v,bounded,equal⟩:=present.property.2.2
  have hull:=present.property.1
  rw [←equal] at hull
  have old : Hull v (-1) 1:=(shrink bounded hull).2
  have black:=present.property.2.1 (0 : Fin 1)
  change present.val 0=true at black
  rw [←equal] at black
  change rule (v (-1)) (v 0) (v 1)=true at black
  simp [rule,old.1,old.2.1] at black

end Rule30Submission.Genealogy
