import R036

namespace Rule30Submission.EastOp
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission.Preload
abbrev Stream := Nat→Bool

/-- Time-normalized column one for a temporally driven, initially white east. -/
def E (c : Stream) (t : Nat) := site blank c (t+1) 1

private theorem zero_site (R : Int→Bool) (c : Stream) (j : Nat) :
    site R c 0 (j+1)=R ((j+1:Nat):Int) := rfl

/-- Delete the first tick and first spatial column simultaneously. -/
theorem shift (c : Stream) (t j : Nat) :
    site blank (E c) t j=site blank c (t+1) (j+1) := by
  induction t generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [zero_site,tick,zero_site,zero_site,zero_site];rfl
  | succ t ih =>
    cases j with
    | zero => rfl
    | succ j => rw [tick,tick,ih,ih,ih]

/-- Arbitrarily many spatial compositions are readings in one genuine
spacetime. Their observation time moves by exactly their spatial depth. -/
theorem power (c : Stream) (k t : Nat) : (E^[k]) c t=site blank c (t+k) k := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply,ih,shift];rfl

def suffixAction (k h : Nat) (w : Word h) (c : Stream) (t : Nat) := (E^[k]) (splice w c) (h+t)

/-- The section associated with a finite temporal prefix is the normalized
column of its finite eastern profile. The same profile works for all future
drivers and all spatial powers. -/
theorem section_of_load (R : Int→Bool) (h : Nat) (w : Word h)
    (bounded : ∀j : Nat,h<j → R (j:Int)=false)
    (loads : ∀i : Fin h,load h w i=R ((i.val+1:Nat):Int)) (c : Stream) (k t : Nat) :
    suffixAction k h w c t=site R c (t+k) k := by
  have row (j : Nat) (pos : 0<j) : site blank (splice w c) h j=R (j:Int) := by
    by_cases near : j≤h
    · obtain ⟨a,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
      let i : Fin h:=⟨a,by omega⟩
      exact ((terminal w c).1 i).trans (loads i)
    · have far : h<j:=by omega
      exact ((terminal w c).2 j far).trans (bounded j far).symm
  unfold suffixAction
  rw [power,show h+t+k=h+(t+k) by omega,
    restart R (splice w c) c h (fun n=>by simp [splice]) row]

/-- Every positive finite profile is available at the common prefix level h
that contains its support. Uniqueness concerns the loading prefix, without
presuming that different profiles always have different response streams. -/
theorem all_profiles (R : Int→Bool) (h : Nat) (bounded : ∀j : Nat,h<j → R (j:Int)=false) :
    ∃! w : Word h,
      (∀ i : Fin h,load h w i=R ((i.val+1:Nat):Int)) ∧
      ∀ c : Stream,∀ k t : Nat,suffixAction k h w c t=site R c (t+k) k := by
  obtain ⟨w,codes⟩:=(bijection h).surjective (fun i=>R ((i.val+1:Nat):Int))
  have loaded (i : Fin h) :=congrFun codes i
  exact ⟨w,⟨loaded,section_of_load _ _ _ bounded loaded⟩,
    fun v h' =>(bijection h).injective (funext fun i=>(h'.1 i).trans (loaded i).symm)⟩

private def mark (d : Nat) (x : Int) := decide (x=(d:Int))
private def zeros : Stream:=fun _=>false

/-- The first black site reaches its nearest western blank receiver at unit
speed, also with the fixed white drive at coordinate zero. -/
private theorem front (d a : Nat) :
    (∀j : Nat,j+a<d → site (mark d) zeros a j=false) ∧
    (∀j : Nat,0<j → j+a=d → site (mark d) zeros a j=true) := by
  induction a with
  | zero =>
    constructor
    · intro j far
      cases j with
      | zero => rfl
      | succ j => rw [zero_site];exact decide_eq_false (by omega : ((j+1:Nat):Int)≠d)
    · intro j pos at_
      obtain ⟨l,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
      rw [zero_site];simp [mark,show ((l+1:Nat):Int)=d by omega]
  | succ a ih =>
    constructor
    · intro j far
      cases j with
      | zero => rfl
      | succ j => rw [tick,ih.1 j (by omega),ih.1 (j+1) (by omega),ih.1 (j+2) (by omega)];rfl
    · intro j pos at_
      obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
      rw [tick,ih.1 j (by omega),ih.1 (j+1) (by omega),ih.2 (j+2) (by omega) (by omega)]
      rfl

/-- At a single common input level h, the section of E^k can wait any
requested d ticks, provided the pulse at 2k+d is within the loadable row. -/
theorem delay (k h d : Nat) (positive : 0<k) (room : 2*k+d≤h) :
    ∃ w : Word h, (∀t<d,suffixAction k h w (fun _=>false) t=false) ∧
      suffixAction k h w (fun _=>false) d=true := by
  let pos:=2*k+d
  have small (j : Nat) (far : h<j) : mark pos (j:Int)=false:=by
    simp [mark,show (j:Int)≠(pos:Int) by dsimp [pos];omega]
  obtain ⟨w,⟨_,reads⟩,_⟩:=all_profiles (mark pos) h small
  refine ⟨w,fun t early=>?_,?_⟩
  · exact (reads zeros k t).trans ((front pos (t+k)).1 k (by dsimp [pos];omega))
  · exact (reads zeros k d).trans ((front pos (d+k)).2 k positive (by dsimp [pos];omega))

/-- Mutually different sections for one E^k at a single input-prefix
level. A single common zero continuation already distinguishes them. -/
theorem distinct_sections (k n : Nat) (positive : 0<k) :
    ∃ words : Fin (n+1)→Word (2*k+n),
      Function.Injective (fun i=>suffixAction k (2*k+n) (words i) (fun _=>false)) := by
  classical
  have candidates (i : Fin (n+1)):=delay k (2*k+n) i.val positive (by have :=i.isLt;omega)
  let pick (i : Fin (n+1)):=(candidates i).choose
  refine ⟨pick,?_⟩
  intro i j eqn
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with low|same|high
  · have eq:=congrFun eqn i.val
    exact False.elim ((by decide : true≠false) (((candidates i).choose_spec.2).symm.trans
      (eq.trans ((candidates j).choose_spec.1 i.val low))))
  · exact same
  · have eq:=congrFun eqn j.val
    exact False.elim (Bool.false_ne_true (((candidates i).choose_spec.1 j.val high).symm.trans
      (eq.trans ((candidates j).choose_spec.2))))

/-- Every positive iterate already fails to be identity on a prefix of
length 2k+1, witnessed by a driver that is permanently white from 2k on. -/
theorem infinite_order (k : Nat) (positive : 0<k) :
    ∃ c : Stream,(∀t≥2*k,c t=false) ∧ (E^[k]) c (2*k)=true := by
  obtain ⟨w,_,different⟩:=delay k (2*k) 0 positive (by omega)
  refine ⟨splice w (fun _=>false),fun t late=>by simp [splice,show ¬t<2*k by omega],?_⟩
  simpa only [suffixAction,Nat.add_zero] using different


/-- The OR is evaluated on two neighboring normalized columns, with the
one-tick and two-tick lags dictated by their different moving origins. -/
theorem nonlinear (c : Stream) (t : Nat) :
    xor (E c (t+2)) (c (t+2))=(E c (t+1) || E (E c) t) := by
  have right_ : E (E c) t=site blank c (t+2) 2:=shift c (t+1) 1
  change xor (site blank c (t+2+1) 1) (c (t+2))=(site blank c (t+2) 1 || E (E c) t)
  rw [right_]
  change xor (site blank c (t+2+1) (0+1)) (c (t+2))=_
  rw [tick]
  exact (by decide : ∀ a b d : Bool,xor (rule a b d) a=(b || d)) _ _ _

private theorem first_bits (c : Stream) : E c 0=c 0 ∧ E c 1=xor (c 1) (c 0) := by
  simp [E,site,rh,blank,rule]

private theorem normalized_two {c : Stream} (period : E (E c)=c) (start : c 0=true) :
    ∀ t,c (t+1)=c 1 := by
  let b:=E c
  have pair (t : Nat) : xor (c (t+2)) (b (t+2))=(b (t+1) || c t) ∧
      xor (c (t+2)) (b (t+2))=(c (t+1) || b t) := by
    have one:=nonlinear c t
    rw [period,Bool.xor_comm] at one
    have two:=nonlinear (E c) t
    rw [period] at two
    exact ⟨one,two⟩
  have step_ (t:Nat) (a:c t≠b t) (d:c (t+1)≠b (t+1)) :
      c (t+1)=c t ∧ c (t+2)≠b (t+2) :=
    (by decide : ∀ l r m n u v : Bool,l≠r → m≠n →
      xor u v=(n || l) → xor u v=(m || r) → m=l ∧ u≠v) _ _ _ _ _ _ a d (pair t).1 (pair t).2
  have first : c 1≠b 1 := by
    rw [show b 1=xor (c 1) (c 0) from (first_bits c).2,start]
    cases c 1 <;> decide
  have second : c 2≠b 2 := by
    have rel:=(pair 0).1
    rw [start,Bool.or_true] at rel
    exact (by decide : ∀ a b : Bool,xor a b=true → a≠b) _ _ rel
  have all_ (n : Nat) : c (n+1)≠b (n+1) ∧ c (n+2)≠b (n+2) ∧ c (n+1)=c 1 := by
    induction n with
    | zero => exact ⟨first,second,rfl⟩
    | succ n ih =>
      obtain ⟨same,diff⟩:=step_ (n+1) ih.1 ih.2.1
      exact ⟨ih.2.1,diff,same.trans ih.2.2⟩
  exact fun t=>(all_ t).2.2

def waitZeros (n : Nat) (c : Stream) := splice (fun _ : Fin n=>false) c

private theorem calm (c : Stream) (n : Nat) (prior : ∀t<n,c t=false) :
    ∀j : Nat,0<j → site blank c n j=false := by
  induction n with
  | zero =>
    intro j pos
    obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
    rfl
  | succ n ih =>
    have all_ (j : Nat) : site blank c n j=false := by
      cases j with
      | zero => exact prior n (by omega)
      | succ j => exact ih (fun t ht=>prior t (by omega)) _ (by omega)
    intro j pos
    obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
    rw [tick,all_,all_,all_];rfl

private theorem delayed (n : Nat) (c : Stream) : E (waitZeros n c)=waitZeros n (E c) := by
  let a:=waitZeros n c
  have before (t : Nat) (early:t<n) : a t=false:=dite_eq_left early
  have after_ (t :Nat) : a (n+t)=c t:=by simp [a,waitZeros,splice]
  funext t
  by_cases early:t<n
  · have quiet:=calm a t (fun s hs=>before s (by omega))
    change site blank a (t+1) (0+1)=_
    rw [tick,quiet 1 (by omega),quiet 2 (by omega)]
    change xor (a t) (false || false)=_
    rw [before t early];change false=splice (fun _ : Fin n=>false) (E c) t
    exact (show splice (fun _ : Fin n=>false) (E c) t=false from dite_eq_left early).symm
  · let s:=t-n
    have now : t=n+s:=by dsimp [s];omega
    have row (j : Nat) (pos : 0<j) : site blank a n j=blank (j:Int):=calm a n before j pos
    have restart_:=restart blank a c n after_ row (s+1) 1
    change site blank a (t+1) 1=_
    rw [now,show n+s+1=n+(s+1) by omega,restart_]
    simp [waitZeros,splice,E]

/-- A leading one followed by the constant b stream. -/
def switch (b : Bool) (t : Nat) := if t=0 then true else b

/-- A single pulse turns into a permanent black step, and the permanent
step turns back into exactly one pulse. Both are actual blank-east responses. -/
theorem swap (b : Bool) : E (switch b)=switch (!b) := by
  cases b with
  | false =>
    have on (n : Nat) : site blank (switch false) (n+1) 1=true := by
      induction n with
      | zero => decide
      | succ n ih =>
        change site _ _ ((n+1)+1) (0+1)=_
        rw [tick,ih]
        change rule (switch false (n+1)) true _=true
        simp [switch,rule]
    funext t
    simpa [switch,E] using on t
  | true =>
    have wall (n : Nat) : site blank (switch true) (n+2) 1=false ∧ site blank (switch true) (n+2) 2=true := by
      induction n with
      | zero => decide
      | succ n ih =>
        constructor
        · change site _ _ (n+2+1) (0+1)=_
          rw [tick,ih.1,ih.2]
          change rule (switch true (n+2)) false true=false
          simp [switch,rule]
        · change site _ _ (n+2+1) (1+1)=_
          rw [tick,ih.1,ih.2];simp [rule]
    funext t
    cases t with
    | zero => decide
    | succ t => exact (wall t).1

private theorem zero_fixed : E zeros=zeros := by
  funext t
  change site blank zeros (t+1) 1=false
  exact calm zeros (t+1) (fun _ _=>rfl) 1 (by omega)

/-- Complete classification of binary streams with spatial composition
period dividing two. Waiting through any finite initial white stretch
does not change the pulse/step alternatives. -/
theorem two_cycle (c : Stream) :
    E (E c)=c ↔ c=(fun _=>false) ∨ ∃ n b,c=waitZeros n (switch b) := by
  constructor
  · intro locks
    by_cases hit : ∃n,c n=true
    · let n:=Nat.find hit
      let a (t:Nat):=c (n+t)
      have origin : a 0=true:=by simpa [a,n] using Nat.find_spec hit
      have spread : c=waitZeros n a := by
        funext t
        by_cases early:t<n
        · rw [show waitZeros n a t=false from dite_eq_left early]
          exact (by decide : ∀ b : Bool,b≠true → b=false) _ (Nat.find_min hit early)
        · rw [show waitZeros n a t=a (t-n) from dite_eq_right early]
          change c t=c (n+(t-n));congr 1;omega
      have tail_ : E (E a)=a := by
        rw [spread,delayed,delayed] at locks
        funext t
        have rd:=congrFun locks (n+t)
        simpa [waitZeros,splice] using rd
      have constant:=normalized_two tail_ origin
      refine Or.inr ⟨n,a 1,spread.trans (congrArg (waitZeros n) (funext fun t=>?_))⟩
      cases t with
      | zero => exact origin
      | succ t => exact constant t
    · exact Or.inl (funext fun t=>(by decide : ∀ b : Bool,b≠true → b=false) _ (fun ht=>hit ⟨t,ht⟩))
  · rintro (rfl|⟨n,b,rfl⟩)
    · exact (congrArg E zero_fixed).trans zero_fixed
    · rw [delayed,delayed,swap,swap,Bool.not_not]

theorem fixed_iff (c : Stream) : E c=c ↔ c=(fun _=>false) := by
  constructor
  · intro locks
    funext t
    have test:=nonlinear c t
    rw [locks,locks,Bool.xor_self] at test
    exact (by decide : ∀ a b : Bool,false=(a || b) → b=false) _ _ test
  · rintro rfl;exact zero_fixed

private def Tri (F : Stream→Stream) :=
  ∀ a b : Stream,∀t : Nat,(∀s<t,a s=b s) → xor (F a t) (a t)=xor (F b t) (b t)

private theorem triangular : Tri E := by
  intro a b t prior
  have right_ (n : Nat) (cap : n≤t) (j : Nat) (pos : 0<j) :
      site blank a n j=site blank b n j := by
    induction n generalizing j with
    | zero =>
      obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
      rfl
    | succ n ih =>
      have region (x : Nat) : site blank a n x=site blank b n x := by
        cases x with
        | zero => exact prior n (by omega)
        | succ x => exact ih (by omega) _ (by omega)
      obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
      rw [tick,tick,region j,region (j+1),region (j+2)]
  change xor (site blank a (t+1) (0+1)) (a t)=xor (site blank b (t+1) (0+1)) (b t)
  rw [tick,tick,right_ t le_rfl 1 (by omega),right_ t le_rfl 2 (by omega)]
  exact (by decide : ∀ a b x y : Bool, xor (rule a x y) a=xor (rule b x y) b) _ _ _ _

private theorem tri_power (k : Nat) : Tri (E^[k]) := by
  induction k with
  | zero => intro a b t _;simp
  | succ k ih =>
    let G:=E^[k]
    intro a b t head
    have g (s : Nat) (early : s≤t) :
        xor (G a s) (a s)=xor (G b s) (b s) := ih a b s (fun i small=>head i (by omega))
    have prefix_ (s : Nat) (early:s<t) : G a s=G b s := by
      have read:=g s (by omega)
      rw [head s early] at read;exact Bool.xor_left_inj.mp read
    have top:=triangular (G a) (G b) t prefix_
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact (by decide : ∀ A B U V X Y : Bool, xor A U=xor B V → xor U X=xor V Y →
      xor A X=xor B Y) _ _ _ _ _ _ top (g t le_rfl)

/-- An odd return of a triangular binary prefix map must be a fixed point.
Inductively the orbit has a common prefix; there is only one XOR increment
on the following bit, and an odd cycle cannot toggle that bit. -/
private theorem odd_root (F : Stream→Stream) (tri : Tri F) (c : Stream) (m : Nat)
    (closed : (F^[2*m+1]) c=c) : F c=c := by
  let a (i : Nat):=(F^[i]) c
  have all_ (t : Nat) : ∀ i,a i t=c t := by
    induction t using Nat.strong_induction_on with
    | h t earlier =>
      let d:=xor (F c t) (c t)
      have next_ (i : Nat) : a (i+1) t=xor (a i t) d := by
        have test:=tri (a i) c t (fun k past=>earlier k past i)
        rw [show a (i+1)=F (a i) from Function.iterate_succ_apply' ..]
        exact (by decide : ∀ u v d : Bool,xor u v=d → u=xor v d) _ _ _ test
      have even (j : Nat) : a (2*j) t=c t := by
        induction j with
        | zero => rfl
        | succ j ih =>
          rw [show 2*(j+1)=2*j+1+1 by omega,next_,next_,Bool.xor_assoc,Bool.xor_self,Bool.xor_false,ih]
      have end_ : a (2*m+1) t=c t:=congrFun closed t
      rw [next_,even] at end_
      have quiet : d=false := (by decide : ∀ b d : Bool,xor b d=b → d=false) _ _ end_
      intro i
      induction i with
      | zero => rfl
      | succ i ih => rw [next_,quiet,Bool.xor_false,ih]
  exact funext (fun t=>all_ t 1)

/-- Every odd factor of a proposed finite spatial-composition period can
be stripped. Thus an odd period forces the all-white word, and a period
twice an odd number forces exactly one of the previously classified words. -/
theorem odd_factor (k m : Nat) (c : Stream) :
    (E^[k*(2*m+1)]) c=c ↔ (E^[k]) c=c := by
  rw [Function.iterate_mul]
  constructor
  · exact odd_root (E^[k]) (tri_power k) c m
  · intro fixed
    exact Function.iterate_fixed fixed _

/-- A linear control switches the pulse response off at the third sample.
The OR step of Rule 30 keeps that same response black. -/
def linearSite (c : Stream) (t j : Nat) : Bool :=
  match t,j with
  | _,0 => c t
  | 0,_+1 => false
  | s+1,i+1 => xor (linearSite c s i) (xor (linearSite c s (i+1)) (linearSite c s (i+2)))

theorem rule150_control :
    linearSite (switch false) 3 1=false ∧ E (switch false) 2=true := by decide

def central (t : Nat) := cell t 0

private theorem guided (u : Nat→Int→Bool)
    (dyn : ∀t x,u (t+1) x=rule (u t (x-1)) (u t x) (u t (x+1)))
    (initial : ∀x:Nat,0<x → u 0 (x:Int)=false) (t j : Nat) :
    site blank (fun s=>u s 0) t j=u t (j:Int) := by
  induction t generalizing j with
  | zero => cases j with
    | zero => rfl
    | succ j => exact (initial (j+1) (by omega)).symm
  | succ t ih =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [tick,ih,ih,ih,dyn,show ((j+1:Nat):Int)-1=(j:Int) by omega,
        show ((j+1:Nat):Int)+1=((j+2:Nat):Int) by omega]

/-- Normalized spatial recurrence extends to every site of any genuine
history whose initial positive half-line is white. Future pairs of adjacent
columns reconstruct each preceding western column. -/
theorem translation (u : Nat→Int→Bool)
    (dyn : ∀t x,u (t+1) x=rule (u t (x-1)) (u t x) (u t (x+1)))
    (initial : ∀x:Nat,0<x → u 0 (x:Int)=false) (k : Nat)
    (returns : (E^[k]) (fun t=>u t 0)=(fun t=>u t 0)) :
    ∀t x,u (t+k) (x+k)=u t x := by
  let Matches (x : Int):=∀t : Nat,u (t+k) (x+k)=u t x
  have outside (t j : Nat) (far : t<j) : u t (j:Int)=false := by
    induction t generalizing j with
    | zero => exact initial j far
    | succ t ih =>
      obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
      rw [dyn,show ((j+1:Nat):Int)-1=(j:Int) by omega,show ((j+1:Nat):Int)+1=((j+2:Nat):Int) by omega,
        ih j (by omega),ih (j+1) (by omega),ih (j+2) (by omega)];rfl
  have east (j : Nat) : Matches (j:Int) := by
    intro t
    by_cases late:j≤t
    · have iterate : (E^[j+k]) (fun s=>u s 0)=(E^[j]) (fun s=>u s 0) := by
        rw [Function.iterate_add_apply,returns]
      have copy:=congrFun iterate (t-j)
      rw [power,power,guided u dyn initial,guided u dyn initial,
        show t-j+(j+k)=t+k by omega,show t-j+j=t by omega,Nat.cast_add] at copy
      exact copy
    · rw [show (j:Int)+k=((j+k:Nat):Int) by omega,outside (t+k) (j+k) (by omega),outside t j (by omega)]
  have left (x : Int) (c : Matches x) (r : Matches (x+1)) : Matches (x-1) := by
    intro t
    have up:=c (t+1)
    rw [show t+1+k=t+k+1 by omega,dyn,dyn,c t,show x+(k:Int)+1=x+1+k by omega,r t] at up
    simpa only [show x-1+(k:Int)=x+k-1 by omega] using Bool.xor_left_inj.mp up
  have west (d : Nat) : Matches (-(d:Int)) ∧ Matches (-(d:Int)+1) := by
    induction d with
    | zero => simpa using And.intro (east 0) (east 1)
    | succ d ih =>
      refine ⟨?_,?_⟩
      · simpa only [show -((d+1:Nat):Int)= -(d:Int)-1 by omega] using left _ ih.1 ih.2
      · simpa only [show -((d+1:Nat):Int)+1= -(d:Int) by omega] using ih.1
  intro t x
  by_cases hx:0≤x
  · simpa only [Int.toNat_of_nonneg hx] using east x.toNat t
  · have eq : -((-x).toNat:Int)=x:=by omega
    simpa only [eq] using (west (-x).toNat).1 t

/-- The singleton's two expanding boundaries prohibit every positive
spatial-composition return. This statement concerns composition of E;
it does not assert temporal nonperiodicity of the center. -/
theorem singleton_no_return (k : Nat) (pos : 0<k) : (E^[k]) central≠central := by
  intro returns
  have crossing:=translation cell (fun t x=>rfl) (fun x high=>Rule30Diagonals.cell_eq_false_of_gt _ _ (by omega))
    k returns 0 (-((2*k:Nat):Int))
  rw [Nat.zero_add,show -((2*k:Nat):Int)+k= -(k:Int) by omega,cell_left_edge,
    cell_eq_false_of_lt 0 _ (by omega)] at crossing
  contradiction

theorem faithful (k : Nat) : Function.Injective (E^[k]) := by
  intro a b same
  funext t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    have test:=tri_power k a b t ih
    rw [same] at test
    exact Bool.xor_right_inj.mp test

/-- All normalized positive-column histories of the singleton are distinct. -/
theorem singleton_columns : Function.Injective (fun k : Nat=>(E^[k]) central) := by
  have apart (a b : Nat) (earlier:a<b) (eq : (E^[a]) central=(E^[b]) central) : False := by
    have t:=congrArg (fun f : Stream=>f) eq.symm
    rw [show b=a+(b-a) by omega,Function.iterate_add_apply] at t
    exact singleton_no_return (b-a) (by omega) (faithful a t)
  intro a b same
  rcases lt_trichotomy a b with l|e|r
  · exact False.elim (apart _ _ l same)
  · exact e
  · exact False.elim (apart _ _ r same.symm)

end Rule30Submission.EastOp
