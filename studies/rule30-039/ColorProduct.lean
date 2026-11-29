import ClockOutputs

namespace Rule30Submission.ColorProduct
open ClockMonoid ClockOutputs

/-- Empty output set, exactly one output color, or two or more distinct outputs. -/
inductive Tag (K : Type) where
  | absent | single (key : K) | many

def Fits {K X : Type} (decode : K→X) : Tag K → Set X → Prop
  | .absent,S => S=∅
  | .single k,S => S={decode k}
  | .many,S => ∃ x∈S,∃ y∈S,x≠y

def merge {K : Type} [DecidableEq K] : Tag K → Tag K → Tag K
  | .absent,b => b
  | a,.absent => a
  | .single a,.single b => if a=b then .single a else .many
  | _,_ => .many

def times {K J : Type} : Tag K → Tag J → Tag (K×J)
  | .absent,_ | _,.absent => .absent
  | .single a,.single b => .single (a,b)
  | _,_ => .many

private theorem multiple {X : Type} {S T : Set X} (h : ∃ x∈S,∃ y∈S,x≠y) (inc : S⊆T) :
    ∃ x∈T,∃ y∈T,x≠y := by
  rcases h with ⟨x,hx,y,hy,ne⟩;exact ⟨x,inc hx,y,inc hy,ne⟩

private theorem merge_sound {K X : Type} [DecidableEq K] (dec : K→X) (inj : Function.Injective dec)
    (a b : Tag K) (S T : Set X) (h : Fits dec a S) (g : Fits dec b T) : Fits dec (merge a b) (S∪T) := by
  cases a with
  | absent => change S=∅ at h; simpa [merge,h] using g
  | many =>
    have good:=multiple h (Set.subset_union_left (s:=S) (t:=T))
    cases b <;> exact good
  | single x =>
    cases b with
    | absent => change T=∅ at g; simpa [merge,g] using h
    | many => exact multiple g Set.subset_union_right
    | single y =>
      change S={dec x} at h; change T={dec y} at g
      by_cases same:x=y
      · subst y; simp [merge,Fits,h,g]
      · simp only [merge,ite_eq_right same,Fits]
        exact ⟨dec x,Or.inl (h ▸ Set.mem_singleton _),dec y,Or.inr (g ▸ Set.mem_singleton _),fun e=>same (inj e)⟩

private theorem times_sound {K J X Y : Type} (dec : K→X) (read : J→Y) (a : Tag K) (b : Tag J)
    (S : Set X) (T : Set Y) (h : Fits dec a S) (g : Fits read b T) :
    Fits (fun k : K×J=>(dec k.1,read k.2)) (times a b) (S ×ˢ T) := by
  cases a with
  | absent => change S=∅ at h; simp [times,Fits,h]
  | single k =>
    change S={dec k} at h
    cases b with
    | absent => change T=∅ at g;simp [times,Fits,g]
    | single j => change T={read j} at g;simp [times,Fits,h,g]
    | many =>
      obtain ⟨x,hx,y,hy,ne⟩:=g
      have on : dec k∈S:=h ▸ Set.mem_singleton _
      exact ⟨(dec k,x),⟨on,hx⟩,(dec k,y),⟨on,hy⟩,fun e=>ne (congrArg Prod.snd e)⟩
  | many =>
    obtain ⟨x,hx,y,hy,ne⟩:=h
    cases b with
    | absent => change T=∅ at g;simp [times,Fits,g]
    | single j =>
      have on : read j∈T:=g ▸ Set.mem_singleton _
      exact ⟨(x,read j),⟨hx,on⟩,(y,read j),⟨hy,on⟩,fun e=>ne (congrArg Prod.fst e)⟩
    | many =>
      obtain ⟨z,hz,_,_,_⟩:=g
      exact ⟨(x,z),⟨hx,hz⟩,(y,z),⟨hy,hz⟩,fun e=>ne (congrArg Prod.fst e)⟩

/-- The direct product loops only over middle vertices, assigns a pair of
colors to a concatenation of unique pieces, and merges competing choices. -/
def scan {Q K J : Type} [DecidableEq K] [DecidableEq J] (L : Q→Tag K) (R : Q→Tag J) : List Q→Tag (K×J)
  | []=>.absent
  | q::qs=>merge (times (L q) (R q)) (scan L R qs)

private def gather {Q X Y : Type} (F : Q→Set X) (G : Q→Set Y) (qs : List Q) : Set (X×Y) :=
  {z | ∃ q∈qs,z.1∈F q ∧ z.2∈G q}

theorem scan_sound {Q K J X Y : Type} [DecidableEq K] [DecidableEq J]
    (c : K→X) (d : J→Y) (hc : Function.Injective c) (hd : Function.Injective d)
    (L : Q→Tag K) (R : Q→Tag J) (F : Q→Set X) (G : Q→Set Y)
    (h : ∀ q,Fits c (L q) (F q)) (g : ∀ q,Fits d (R q) (G q)) (qs : List Q) :
    Fits (fun k : K×J=>(c k.1,d k.2)) (scan L R qs) (gather F G qs) := by
  induction qs with
  | nil => ext z; simp [gather]
  | cons q qs ih =>
    have inj : Function.Injective (fun k : K×J=>(c k.1,d k.2)) := by
      intro i j eq;exact Prod.ext (hc (congrArg Prod.fst eq)) (hd (congrArg Prod.snd eq))
    have eqn : gather F G (q::qs)= (F q ×ˢ G q) ∪ gather F G qs := by
      ext z; change (∃ t∈q::qs,z.1∈F t ∧ z.2∈G t) ↔ _
      simp only [List.mem_cons,exists_eq_or_imp,Set.mem_union,Set.mem_prod,gather,Set.mem_ofPred_eq]
    rw [eqn];exact merge_sound _ inj _ _ _ _ (times_sound _ _ _ _ _ _ (h q) (g q)) ih

private theorem split {Q : Type} (A : Bool→Rel Q) (l : Q→Bool) (v w : List Bool) (p : Q×Q) (h : List Bool) :
    h∈out A l (v++w) p ↔ ∃ i x y,x∈out A l v (p.1,i) ∧ y∈out A l w (i,p.2) ∧ h=x++y := by
  induction v generalizing p h with
  | nil =>
    constructor
    · intro ok; exact ⟨p.1,[],h,⟨rfl,rfl⟩,ok,rfl⟩
    · rintro ⟨i,_,y,⟨eq,rfl⟩,hy,rfl⟩;change p.1=i at eq;subst i;exact hy
  | cons c v ih =>
    constructor
    · rintro ⟨i,z,edge,ok,rfl⟩
      obtain ⟨u,x,y,hx,hy,rfl⟩:=(ih (i,p.2) z).mp ok
      exact ⟨u,l p.1::x,y,⟨i,x,edge,hx,rfl⟩,hy,rfl⟩
    · rintro ⟨u,_,y,⟨i,x,edge,hx,rfl⟩,hy,rfl⟩
      exact ⟨i,x++y,edge,(ih (i,p.2) _).mpr ⟨u,x,y,hx,hy,rfl⟩,rfl⟩

private theorem length_ {Q : Type} (A : Bool→Rel Q) (l : Q→Bool) (w : List Bool)
    (p : Q×Q) (h : List Bool) (in_ : h∈out A l w p) : h.length=w.length := by
  induction w generalizing p h with
  | nil => obtain ⟨_,rfl⟩:=in_;rfl
  | cons c w ih => obtain ⟨i,z,_,hz,rfl⟩:=in_;simpa using ih (i,p.2) z hz

private theorem asImage {K X Y : Type} (t : Tag K) (dec : K→X) (f : X→Y) (S : Set X)
    (inj : Set.InjOn f S) (ok : Fits dec t S) : Fits (fun k=>f (dec k)) t (f '' S) := by
  cases t with
  | absent => change S=∅ at ok;simp [Fits,ok]
  | single k => change S={dec k} at ok;simp [Fits,ok]
  | many => rcases ok with ⟨x,hx,y,hy,ne⟩;exact ⟨f x,⟨x,hx,rfl⟩,f y,⟨y,hy,rfl⟩,fun eq=>ne (inj hx hy eq)⟩

/-- Constructive multiplication for clock words with a finite enumeration of
middle states. The represented output colors can be paired because each left
word has the same length. No comparison of actual path strings is needed. -/
theorem clock_product {Q K J : Type} [DecidableEq K] [DecidableEq J] (A : Bool→Rel Q) (l : Q→Bool)
    (v w : List Bool) (p : Q×Q) (qs : List Q) (all_ : ∀q,q∈qs)
    (c : K→List Bool) (d : J→List Bool) (hc : Function.Injective c) (hd : Function.Injective d)
    (L : Q→Tag K) (R : Q→Tag J)
    (h : ∀q,Fits c (L q) (out A l v (p.1,q))) (g : ∀q,Fits d (R q) (out A l w (q,p.2))) :
    Fits (fun k : K×J=>c k.1 ++ d k.2) (scan L R qs) (out A l (v++w) p) := by
  let F (q : Q):=out A l v (p.1,q)
  let G (q : Q):=out A l w (q,p.2)
  let join_ (z : List Bool × List Bool):=z.1++z.2
  have agree : out A l (v++w) p=join_ '' (gather F G qs) := by
    ext t; rw [split]; constructor
    · rintro ⟨q,x,y,hx,hy,rfl⟩; exact ⟨(x,y),⟨q,all_ q,hx,hy⟩,rfl⟩
    · rintro ⟨⟨x,y⟩,⟨q,_,hx,hy⟩,rfl⟩;exact ⟨q,x,y,hx,hy,rfl⟩
  have inj : Set.InjOn join_ (gather F G qs) := by
    rintro ⟨x,y⟩ ⟨s,_,hx,hy⟩ ⟨x',y'⟩ ⟨s',_,hx',hy'⟩ eq
    obtain ⟨rfl,rfl⟩:=List.append_inj eq ((length_ A l v _ _ hx).trans (length_ A l v _ _ hx').symm)
    rfl
  rw [agree];exact asImage _ _ _ _ inj (scan_sound c d hc hd L R F G h g qs)

/-- The paired colors can again be used as injectively named outputs for
further products as soon as the left dictionary has the known clock length. -/
theorem paired_dictionary {K J : Type} (c : K→List Bool) (d : J→List Bool) (m : Nat)
    (hc : Function.Injective c) (hd : Function.Injective d) (width : ∀k,(c k).length=m) :
    Function.Injective (fun z : K×J=>c z.1++d z.2) := by
  intro x y eq
  have same:=List.append_inj eq ((width x.1).trans (width y.1).symm)
  exact Prod.ext (hc same.1) (hd same.2)

end Rule30Submission.ColorProduct
