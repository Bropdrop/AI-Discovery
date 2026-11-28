import Ruliology.CellularAutomata.Rule30Prize
import Ruliology.CellularAutomata.Rule30DrivenLeft
import Ruliology.CellularAutomata.Rule30Coupled

namespace Rule30Submission.CenterTransfer
open Ruliology.CellularAutomata Rule30Realization Rule30Jen Rule30Prize

abbrev Config := Int → Bool
abbrev Stream := Nat → Bool
def west (x y : Config) := ∀ i : Int, i≤0 → x i=y i
def next (x : Config) := evol x 1

private theorem next_at (x : Config) (i : Int) : next x i=rule (x (i-1)) (x i) (x (i+1)) := rfl

private theorem west_next {x y : Config} (known : west x y)
    (head : x 1=y 1 ∨ x 0=true) : west (next x) (next y) := by
  intro i hi
  rw [next_at,next_at,known (i-1) (by omega),known i hi]
  by_cases z : i=0
  · subst i
    rcases head with h|h
    · simp [h]
    · have yes := (known 0 (by decide)).symm.trans h
      simp [rule,yes]
  · rw [known (i+1) (by omega)]

/-- For a supplied center prefix, the entire negative half at the next age
is already fixed by the current nonpositive half. -/
private theorem west_prefix {x y : Config} (w : west x y) (H : Nat)
    (c : ∀ t≤H, evol x t 0=evol y t 0) : west (evol x H) (evol y H) := by
  induction H with
  | zero => exact w
  | succ h ih =>
    have prev := ih (fun t ht => c t (by omega))
    intro i hi
    by_cases z : i=0
    · subst i; exact c _ (by omega)
    · change rule _ _ _=rule _ _ _
      rw [prev (i-1) (by omega),prev i hi,prev (i+1) (by omega)]

def inferred (b : Stream) (x : Config) (t : Nat) :=
  xor (b (t+1)) (Rule30DrivenLeft.L b x t (-1))

/-- At every white tick the right neighbor is forced once the INITIAL LEFT
half and the candidate center are known. No right initial data are used. -/
theorem inferred_white {x : Config} {b : Stream} (real : ∀ t, evol x t 0=b t)
    {t : Nat} (white : b t=false) : inferred b x t=evol x t 1 := by
  have same : (fun n => evol x n 0)=b := funext real
  have driven := Rule30Coupled.left_eq_L x t (-1) (by decide)
  rw [same] at driven
  unfold inferred
  rw [← driven,← real (t+1)]
  change xor (rule (evol x t (-1)) (evol x t 0) (evol x t 1)) _=_
  rw [real t,white]
  cases evol x t (-1) <;> cases evol x t 1 <;> rfl

/-- Throughout a white center run the inferred right bits never fall. -/
theorem white_run_order {x : Config} {b : Stream} (real : ∀ t, evol x t 0=b t)
    (a n : Nat) (white : ∀ j≤n, b (a+j)=false) (on : inferred b x a=true) :
    inferred b x (a+n)=true := by
  rw [inferred_white real (white n (Nat.le_refl _))]
  have start : evol x a 1=true := (inferred_white real (by simpa using white 0 (by omega))).symm.trans on
  induction n with
  | zero => exact start
  | succ n ih =>
    have prev := ih (fun j hj => white j (by omega))
    change rule (evol x (a+n) 0) (evol x (a+n) 1) (evol x (a+n) 2)=true
    simp [rule,real,white n (by omega),prev]

/-- Period-aligned white runs force the discrepancy on either neighbor to
have contiguous support: it cannot take the values 1,0,1 at three ordered
samples in one run. -/
theorem no_split_discrepancy {x : Config} {a d n i j k : Nat}
    (ij : i≤j) (jk : j≤k) (kn : k≤n)
    (white : ∀ m≤n, evol x (a+m) 0=false ∧ evol x (a+d+m) 0=false)
    (sameNext : ∀ m≤n, evol x (a+m+1) 0=evol x (a+d+m+1) 0)
    (side : Int) (which : side = -1 ∨ side=1)
    (first : evol x (a+i) side ≠ evol x (a+d+i) side)
    (last : evol x (a+k) side ≠ evol x (a+d+k) side) :
    evol x (a+j) side ≠ evol x (a+d+j) side := by
  let B := fun t => evol x t 0
  have rwit (s t m : Nat) (h : ∀ u≤m, B (s+t+u)=false)
      (black : evol x (s+t) 1=true) : evol x (s+t+m) 1=true := by
    have v := white_run_order (x:=x) (b:=B) (fun _ => rfl) (s+t) m h
      ((inferred_white (x:=x) (b:=B) (fun _ => rfl) (by simpa using h 0 (by omega))).trans black)
    exact (inferred_white (x:=x) (b:=B) (fun _ => rfl) (h _ (Nat.le_refl _))).symm.trans v
  have mono (p q : Nat) (pq : p≤q) (hn : q≤n) :
      (evol x (a+p) 1=true → evol x (a+q) 1=true) ∧
      (evol x (a+d+p) 1=true → evol x (a+d+q) 1=true) := by
    have A := rwit a p (q-p) (fun u hu => by simpa [B,Nat.add_assoc] using (white (p+u) (by omega)).1)
    have C := rwit (a+d) p (q-p) (fun u hu => by simpa [B,Nat.add_assoc] using (white (p+u) (by omega)).2)
    simpa [Nat.add_assoc,Nat.add_sub_of_le pq] using And.intro A C
  have equiv (m : Nat) (hm : m≤n) : (evol x (a+m) side=evol x (a+d+m) side) ↔
      evol x (a+m) 1=evol x (a+d+m) 1 := by
    rcases which with rfl|rfl
    · have e := sameNext m hm
      change rule (evol x (a+m) (-1)) (evol x (a+m) 0) (evol x (a+m) 1) =
        rule (evol x (a+d+m) (-1)) (evol x (a+d+m) 0) (evol x (a+d+m) 1) at e
      rw [(white m hm).1,(white m hm).2] at e
      have law (l r u v : Bool) (h : rule l false r = rule u false v) : (l=u ↔ r=v) := by
        cases l <;> cases r <;> cases u <;> cases v <;> simp_all [rule]
      exact law _ _ _ _ e
    · exact Iff.rfl
  intro mid
  have eq := (equiv j (by omega)).mp mid
  have start := fun h => first ((equiv i (by omega)).mpr h)
  have stop := fun h => last ((equiv k kn).mpr h)
  have h1 := mono i j ij (by omega)
  have h2 := mono j k jk kn
  cases e : evol x (a+j) 1
  · cases a1 : evol x (a+i) 1 <;> cases b1 : evol x (a+d+i) 1 <;> simp_all
  · have p := h2.1 e
    have q := h2.2 (eq ▸ e)
    exact stop (p.trans q.symm)

-- Only the west half is input to the prefix cover; site 1 is a temporary
-- branch value and all sites farther right are placeholders.
def padded (x : Config) (high : Bool) (i : Int) := if i≤0 then x i else if i=1 then high else false

private theorem padded_west {x y : Config} (w : west x y) (bit : Bool) : west x (padded y bit) :=
  fun i hi => by simpa [padded,hi] using w i hi

private theorem three_steps {x y : Config} (w : west x y) (white : x 0=false) (high : x 1=true) :
    let z := padded y true
    west (next x) (next z) ∧ west (next (next x)) (next (next z)) ∧
      west (next (next (next x))) (next (next (next z))) := by
  let z := padded y true
  have zhigh : z 1=true := rfl
  have zw : z 0=false := (w 0 (by decide)).symm.trans white
  have first := west_next (padded_west w true) (Or.inl (high.trans zhigh.symm))
  have highs : next x 1=true ∧ next z 1=true := by simp [next_at,rule,white,high,zw,zhigh]
  have second := west_next first (Or.inl (highs.1.trans highs.2.symm))
  have eq : next (next x) 1=next (next z) 1 := by
    change rule (next x 0) (next x 1) (next x 2) = rule (next z 0) (next z 1) (next z 2)
    have centers : next x 0 = next z 0 := first 0 (by decide)
    simp [rule,highs.1,highs.2,centers]
  exact ⟨first,second,west_next second (Or.inl eq)⟩

def future (x : Config) : Nat → List Bool
  | 0 => []
  | n+1 => next x 0 :: future (next x) n

def cover (y : Config) : Nat → List (List Bool)
  | 0 => [[]]
  | 1 => [[false],[true]]
  | 2 => [[false,false],[false,true],[true,false],[true,true]]
  | n+3 =>
    let z := padded y false
    let lo := (cover (next z) (n+2)).map (fun w => next z 0 :: w)
    if y 0 then lo else
      let v := next (padded y true)
      let h := (cover (next (next v)) n).map (fun w => v 0 :: next v 0 :: next (next v) 0 :: w)
      lo ++ h

def capacity : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | n+3 => capacity (n+2) + capacity n

theorem fixed_west_cover (n : Nat) (x y : Config) (w : west x y) : future x n ∈ cover y n := by
  induction n using Nat.strongRecOn generalizing x y with
  | ind n ih =>
    match n with
    | 0 => simp [cover,future]
    | 1 => cases h : next x 0 <;> simp [future,cover,h]
    | 2 => cases h : next x 0 <;> cases g : next (next x) 0 <;> simp [future,cover,h,g]
    | n+3 =>
      have low (gate : x 1=false ∨ x 0=true) :
          future x (n+3) ∈ (cover (next (padded y false)) (n+2)).map
          (fun s => next (padded y false) 0 :: s) := by
        have head : x 1=padded y false 1 ∨ x 0=true := gate
        have st := west_next (padded_west w false) head
        refine List.mem_map.mpr ⟨_,ih _ (by omega) _ _ st,?_⟩
        change _ :: _ = next x 0 :: _
        rw [st 0 (by decide)]
      cases black : y 0 with
      | true =>
        simpa [cover,black] using low (Or.inr ((w 0 (by decide)).trans black))
      | false =>
        simp only [cover,black,Bool.false_eq_true,ite_false,List.mem_append]
        cases bit : x 1 with
        | false => exact Or.inl (low (Or.inl bit))
        | true =>
          obtain ⟨a,b,c⟩ := three_steps w ((w 0 (by decide)).trans black) bit
          apply Or.inr
          refine List.mem_map.mpr ⟨_,ih _ (by omega) _ _ c,?_⟩
          simp only [future,a 0 (by decide),b 0 (by decide),c 0 (by decide)]

theorem cover_size (n : Nat) (y : Config) : (cover y n).length ≤ capacity n := by
  induction n using Nat.strongRecOn generalizing y with
  | ind n ih =>
    match n with
    | 0 => simp [cover,capacity]
    | 1 => simp [cover,capacity]
    | 2 => simp [cover,capacity]
    | n+3 =>
      cases b : y 0 <;> simp only [cover,b,Bool.false_eq_true,ite_false,ite_true,
        List.length_append,List.length_map,capacity]
      · exact Nat.add_le_add (ih _ (by omega) _) (ih _ (by omega) _)
      · exact Nat.le_trans (ih _ (by omega) _) (Nat.le_add_right _ _)


/-- Shift once per emitted bit. The first element is the next center reading. -/
def window (b : Stream) (a : Nat) : Nat → List Bool
  | 0 => []
  | n+1 => b (a+1) :: window b (a+1) n

private theorem future_at (x : Config) (a n : Nat) :
    future (evol x a) n = window (fun t => evol x t 0) a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have step : next (evol x a) = evol x (a+1) := rfl
    simp only [future,window,step,ih]

theorem conditional_cover {x y : Config} (w : west x y) (a n : Nat)
    (same : ∀ t≤a, evol x t 0=evol y t 0) :
    window (fun t => evol x t 0) a n ∈ cover (evol y a) n := by
  rw [← future_at]
  exact fixed_west_cover _ _ _ (west_prefix w a same)

theorem three_bit_capacity : capacity 3=5 := rfl

private theorem window_eq {b : Stream} {a d : Nat} (h : ∀ k, b (a+k)=b (a+d+k)) (n : Nat) :
    window b a n = window b (a+d) n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have h' : ∀ k, b (a+1+k)=b (a+1+d+k) := by
      intro k
      simpa only [show a+1+k=a+(k+1) by omega,show a+1+d+k=a+d+(k+1) by omega] using h (k+1)
    simp only [window, h 1, ih h', show a+1+d=a+d+1 by omega]

/-- One period word has to survive *every* aligned cover using the actual singleton west. -/
theorem singleton_phase_cover {T P : Nat} (per : ∀ t, T≤t → center (t+P)=center t)
    (a m n : Nat) (ha : T≤a) : window center a n ∈ cover (evol seed (a+m*P)) n := by
  have aligned (k : Nat) : ∀ j, center (a+k)=center (a+j*P+k) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show a+(j+1)*P+k=a+j*P+k+P by rw [Nat.add_mul]; omega,per _ (by omega)]
      exact ih
  have actual : (fun t => evol seed t 0)=center := funext (fun t => evol_seed t 0)
  rw [window_eq (d:=m*P) (fun k => aligned k m) n,←actual,←future_at]
  exact fixed_west_cover _ _ _ (fun _ _ => rfl)

private theorem cone {x y : Config} (t : Nat) (i : Int)
    (agree : ∀ p, i-t≤p → p≤i+t → x p=y p) : evol x t i = evol y t i := by
  induction t generalizing i with
  | zero => exact agree i (by omega) (by omega)
  | succ t ih =>
    unfold evol
    rw [ih (i-1) (fun p a b => agree _ (by omega) (by omega)),
        ih i (fun p a b => agree _ (by omega) (by omega)),
        ih (i+1) (fun p a b => agree _ (by omega) (by omega))]

def fourSites (u v w z : Bool) (i : Int) : Bool :=
  if i=1 then u else if i=2 then v else if i=3 then w else if i=4 then z else seed i

def five (x : Config) := [x 0,evol x 1 0,evol x 2 0,evol x 3 0,evol x 4 0]

theorem singleton_west_five {x : Config} (known : west x seed) :
    five x = [true,true,false,false,true] ∨ five x = [true,true,false,true,true] := by
  let y := fourSites (x 1) (x 2) (x 3) (x 4)
  have H (n : Nat) (hn : n≤4) : evol x n 0=evol y n 0 := by
    apply cone
    intro i lo hi
    by_cases h : i≤0
    · simp [y,fourSites,show i≠1 by omega,show i≠2 by omega,show i≠3 by omega,show i≠4 by omega,known i h]
    · rcases (show i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with rfl|rfl|rfl|rfl <;> rfl
  have tab (u v w z : Bool) :
      five (fourSites u v w z)=[true,true,false,false,true] ∨
      five (fourSites u v w z)=[true,true,false,true,true] := by
    cases u <;> cases v <;> cases w <;> cases z <;> decide
  have eq : five x = five y := by
    unfold five
    change [evol x 0 0,_,_,_,_]=[evol y 0 0,_,_,_,_]
    rw [H 0 (by decide),H 1 (by decide),H 2 (by decide),H 3 (by decide),H 4 (by decide)]
  exact eq ▸ tab _ _ _ _

theorem both_words_occur :
    five (fourSites true true true true)=[true,true,false,false,true] ∧
    five seed=[true,true,false,true,true] := by decide

/-- The black-tick rule accepts the first four transitions of this candidate.
The following two white ticks demand right bits 1 then 0. -/
theorem forbidden_candidate_latch :
    let b : Stream := fun t => ([true,true,false,false,false] : List Bool)[t%5]!
    (∀ t<4, b t=true → b (t+1)= !(Rule30DrivenLeft.L b seed t (-1))) ∧
    inferred b seed 2=true ∧ inferred b seed 3=false := by
  refine ⟨?_,by decide,by decide⟩
  intro t ht
  rcases (show t=0 ∨ t=1 ∨ t=2 ∨ t=3 by omega) with rfl|rfl|rfl|rfl <;> decide

/-- Center b, observed right bit w on whites, and one free exterior input at site 2. -/
def Strip (b w : Stream) : Prop :=
  ∃ r q : Stream, (∀ t, b t=false → r t=w t) ∧
    ∀ t, r (t+1)=rule (b t) (r t) (q t)

def Links (b w : Stream) : Prop :=
  (∀ t, b t=false → b (t+1)=false → w t=true → w (t+1)=true) ∧
  (∀ t, b t=false → b (t+1)=true → b (t+2)=false → w t=true → w (t+2)=false)

private def fill (b w : Stream) : Stream
  | 0 => if b 0 then false else w 0
  | t+1 => if b (t+1) then (!b t && w t) else w (t+1)

/-- Exact elimination of the hidden black-tick right bits and the free site-2 input. -/
theorem strip_iff_links (b w : Stream) : Strip b w ↔ Links b w := by
  constructor
  · rintro ⟨r,q,obs,step⟩
    constructor
    · intro t h0 h1 hw
      have on := (obs t h0).trans hw
      simp [←obs (t+1) h1,step t,rule,h0,on]
    · intro t h0 h1 h2 hw
      have on := (obs t h0).trans hw
      have first : r (t+1)=true := by rw [step t]; simp [rule,h0,on]
      rw [←obs (t+2) h2,step (t+1)]; simp [rule,h1,first]
  · rintro ⟨cont,gap⟩
    have read (t : Nat) (h : b t=false) : fill b w t=w t := by cases t <;> simp [fill,h]
    have forced (t : Nat) (on : fill b w t=true) : fill b w (t+1) = !b t := by
      cases here : b t with
      | false =>
        have hw := (read t here).symm.trans on
        cases later : b (t+1) <;> simp [fill,later,here,hw,cont t here]
      | true =>
        cases t with
        | zero => simp [fill,here] at on
        | succ u =>
          have prev : b u=false ∧ w u=true := by
            simpa [fill,here] using on
          cases later : b (u+2) <;> simp [fill,later,here,gap u prev.1 here,prev.2]
    refine ⟨fill b w, fun t => xor (b t) (fill b w (t+1)),read,?_⟩
    intro t
    dsimp only
    cases bit : fill b w t with
    | true => rw [forced t bit]; cases b t <;> simp [rule]
    | false => cases b t <;> cases fill b w (t+1) <;> rfl

def BlackOK (b l : Stream) := ∀ t, b t=true → l t= !b (t+1)

def BoundaryOK (b l : Stream) : Prop :=
  ∃ r q : Stream, ∀ t, b (t+1)=rule (l t) (b t) (r t) ∧
    r (t+1)=rule (b t) (r t) (q t)

/-- Fix l(t) to the driven left-neighbor stream to obtain a test that uses
only the proposed center and the initial left half, at infinite horizon. -/
theorem boundary_iff (b l : Stream) :
    BoundaryOK b l ↔ BlackOK b l ∧ Links b (fun t => xor (b (t+1)) (l t)) := by
  constructor
  · rintro ⟨r,q,h⟩
    constructor
    · intro t ht
      have eq := (h t).1
      rw [ht] at eq
      revert eq
      cases l t <;> cases b (t+1) <;> cases r t <;> decide
    · apply (strip_iff_links _ _).mp
      refine ⟨r,q,?_,fun t => (h t).2⟩
      intro t ht
      have eq := (h t).1
      rw [ht] at eq
      dsimp only
      revert eq
      cases l t <;> cases b (t+1) <;> cases r t <;> decide
  · rintro ⟨black,links⟩
    obtain ⟨r,q,obs,step⟩ := (strip_iff_links _ _).mpr links
    refine ⟨r,q,fun t => ⟨?_,step t⟩⟩
    cases bit : b t with
    | true => rw [black t bit]; cases b (t+1) <;> cases r t <;> rfl
    | false => rw [obs t bit]; dsimp only; cases b (t+1) <;> cases l t <;> rfl

/-- Necessary all-time fixed-west constraints for the actual singleton at an arbitrary age. -/
theorem singleton_all_links (T : Nat) {b : Stream} (real : ∀ k, center (T+k)=b k) :
    let l := fun k => Rule30DrivenLeft.L b (cell T) k (-1)
    BlackOK b l ∧ Links b (fun k => xor (b (k+1)) (l k)) := by
  apply (boundary_iff _ _).mp
  refine ⟨fun k => cell (T+k) 1,fun k => cell (T+k) 2,?_⟩
  intro k
  have B : (fun j => cell (T+j) 0)=b := funext real
  have left := Rule30DrivenLeft.cell_eq_L T k (-1) (by decide)
  rw [B] at left
  dsimp only
  rw [left,← real k,← real (k+1)]
  exact ⟨rfl,rfl⟩

/-- Prescribe both the center and its left neighbor, leaving the initial west unrestricted. -/
private def layers (b l : Stream) : Nat → Stream
  | 0 => b
  | 1 => l
  | j+2 => fun t => rule (layers b l (j+1) (t+1)) (layers b l (j+1) t) (layers b l j t)

def initialWest (b l : Stream) (i : Int) := layers b l (-i).toNat 0

private theorem driven_layers (b l : Stream) (t j : Nat) :
    Rule30DrivenLeft.L b (initialWest b l) t (-(j:Int))=layers b l j t := by
  induction t generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [Rule30DrivenLeft.L_zero (by omega)]
      simp [initialWest]
  | succ t ih =>
    cases j with
    | zero => exact Rule30DrivenLeft.L_col0 _
    | succ j =>
      rw [Rule30DrivenLeft.L_succ (by omega)]
      rw [show -((j+1:Nat):Int)-1= -((j+2:Nat):Int) by omega,
          show -((j+1:Nat):Int)+1= -(j:Int) by omega,ih,ih,ih]
      change rule (rule _ _ _) _ _ = _
      exact xor_xor_cancel _ _

/-- A run of n white ticks has exactly one threshold position in 0,...,n,
with n denoting an entirely white right-neighbor run. -/
theorem run_threshold {b w : Stream} (ok : Links b w) (a n : Nat)
    (white : ∀ j<n, b (a+j)=false) :
    ∃ q≤n, ∀ j<n, (w (a+j)=true ↔ q≤j) := by
  by_cases hi : ∃ j, j<n ∧ w (a+j)=true
  · obtain ⟨q,⟨hq,first⟩,small⟩ := Rule30DrivenLeft.exists_least_nat hi
    refine ⟨q,by omega,?_⟩
    intro j hj
    constructor
    · intro bit
      apply Classical.byContradiction
      intro h
      exact small j (by omega) ⟨hj,bit⟩
    · intro qj
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le qj
      induction m with
      | zero => exact first
      | succ m ih =>
        exact ok.1 (a+(q+m)) (white _ (by omega)) (white _ hj) (ih (by omega) (by omega))
  · exact ⟨n,Nat.le_refl _,fun j hj => ⟨fun h => False.elim (hi ⟨j,hj,h⟩),by omega⟩⟩

private def pulses (A D : Nat) (e : Stream) (t : Nat) : Bool :=
  if A≤t ∧ (t-A)%D=0 then e ((t-A)/D) else false

/-- Each separated recurring white-to-black edge supplies an independent
right bit in the free-site-2 model, with the entire driven west enforced. -/
theorem free_rising_slots (b : Stream) (A D : Nat) (hD : 2<D)
    (rise : ∀ k, b (A+D*k)=false ∧ b (A+D*k+1)=true) (e : Stream) :
    ∃ s : Config, BoundaryOK b (fun t => Rule30DrivenLeft.L b s t (-1)) ∧
      ∀ k, inferred b s (A+D*k)=e k := by
  let w := pulses A D e
  let l := fun t => xor (b (t+1)) (b t || w t)
  refine ⟨initialWest b l,?_⟩
  have id (t : Nat) : Rule30DrivenLeft.L b (initialWest b l) t (-1)=l t := driven_layers b l t 1
  have read (t : Nat) (h : b t=false) : inferred b (initialWest b l) t = w t := by
    unfold inferred; rw [id]; dsimp [l]; rw [h]; cases b (t+1) <;> cases w t <;> rfl
  have pulse (t : Nat) (on : w t=true) : ∃ k, t=A+D*k := by
    simp only [w,pulses] at on
    split at on <;> rename_i h
    · refine ⟨(t-A)/D,?_⟩
      have div := Nat.mod_add_div (t-A) D
      omega
    · contradiction
  have atSlot (k : Nat) : w (A+D*k)=e k := by
    simp [w,pulses,Nat.mul_div_cancel_left _ (by omega : 0<D)]
  constructor
  · apply (boundary_iff _ _).mpr
    constructor
    · intro t h
      dsimp only; rw [id]; dsimp [l]; rw [h]; cases b (t+1) <;> rfl
    · change Links b (inferred b (initialWest b l))
      constructor
      · intro t h0 h1 on
        obtain ⟨k,rfl⟩ := pulse t ((read t h0).symm.trans on)
        exact False.elim (Bool.noConfusion (h1.symm.trans (rise k).2))
      · intro t h0 _ h2 on
        obtain ⟨k,rfl⟩ := pulse t ((read t h0).symm.trans on)
        rw [read _ h2]
        have rem : (D*k+2)%D=2 := by simp [Nat.add_mod,Nat.mod_eq_of_lt hD]
        simp [w,pulses,show A+D*k+2-A=D*k+2 by omega,rem]
  · intro k; exact (read _ (rise k).1).trans (atSlot k)

private theorem repeat_period {b : Stream} {T P : Nat}
    (per : ∀ t≥T, b (t+P)=b t) {a : Nat} (ha : T≤a) (k : Nat) : b (a+k*P)=b a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,←Nat.add_assoc,per _ (by omega),ih]

/-- Every mixed eventually periodic candidate admits arbitrary independent
mask bits at a recurring white phase if the west can be chosen freely. -/
theorem every_mixed_clock (b : Stream) (T P : Nat) (hp : 0<P)
    (per : ∀ t≥T, b (t+P)=b t) (white : ∃ t≥T, b t=false)
    (black : ∃ t≥T, b t=true) :
    ∃ A≥T, b A=false ∧ b (A+1)=true ∧ ∀ e : Stream, ∃ s : Config,
      BoundaryOK b (fun t => Rule30DrivenLeft.L b s t (-1)) ∧
      ∀ k, inferred b s (A+(4*P)*k)=e k := by
  obtain ⟨u,hu,zero⟩ := white
  obtain ⟨v,hv,one⟩ := black
  have rise : ∃ a≥T, b a=false ∧ b (a+1)=true := by
    apply Classical.byContradiction
    intro no
    have stay (k : Nat) : b (u+k)=false := by
      induction k with
      | zero => exact zero
      | succ k ih =>
        cases g : b (u+k+1)
        · rfl
        · exact False.elim (no ⟨u+k,by omega,ih,g⟩)
    have big : u≤v+u*P := by have := Nat.le_mul_of_pos_right u hp; omega
    have z := stay (v+u*P-u)
    rw [show u+(v+u*P-u)=v+u*P by omega,repeat_period per hv u,one] at z
    contradiction
  obtain ⟨A,hA,w,h⟩ := rise
  refine ⟨A,hA,w,h,fun e => free_rising_slots b A (4*P) (by omega) (fun k => ?_) e⟩
  have idx : 4*P*k=(4*k)*P := by simp [Nat.mul_comm,Nat.mul_left_comm]
  rw [idx,repeat_period per hA,show A+(4*k)*P+1=A+1+(4*k)*P by omega,
      repeat_period per (by omega : T≤A+1)]
  exact ⟨w,h⟩

def altWhite (t : Nat) := decide (t%2=1)

theorem alternating_free_slots (e : Stream) :
    ∃ s : Config, BoundaryOK altWhite (fun t => Rule30DrivenLeft.L altWhite s t (-1)) ∧
      ∀ k, inferred altWhite s (4*k)=e k := by
  simpa using free_rising_slots altWhite 0 4 (by decide) (fun k => by
    simp [altWhite,show 4*k%2=0 by omega,show (4*k+1)%2=1 by omega]) e

/-- Round-robin diagonalization revisits each member of a countable catalogue cofinally. -/
theorem cofinal_catalogue_escape (catalogue : Nat → Stream) :
    ∃ s : Config, BoundaryOK altWhite (fun t => Rule30DrivenLeft.L altWhite s t (-1)) ∧
      ∀ i B, ∃ k≥B, inferred altWhite s (4*k) ≠ catalogue i (4*k) := by
  let slot := fun n : Nat => n-2^n.log2
  let e := fun n => !(catalogue (slot n) (4*n))
  obtain ⟨s,valid,reads⟩ := alternating_free_slots e
  refine ⟨s,valid,?_⟩
  intro i B
  let m := max i B
  have bound : m<2^m := Nat.lt_two_pow_self
  have hi : i≤m := Nat.le_max_left _ _
  have hb : B≤m := Nat.le_max_right _ _
  let k := 2^m+i
  have log : k.log2=m := (Nat.log2_eq_iff (by dsimp [k]; omega)).mpr (by
    dsimp [k]; rw [Nat.pow_succ]; omega)
  have index : slot k=i := by simp [slot,log,k]
  refine ⟨k,by dsimp [k]; omega,?_⟩
  rw [reads k]
  simp [e,index]

private def coded (c : Nat) (i : Int) := c.testBit (-i-1).toNat

private theorem encode_west (d : Nat) (f : Stream) (off : ∀ n≥d, f n=false) :
    ∃ c : Nat, ∀ n, c.testBit n = f n := by
  induction d generalizing f with
  | zero => exact ⟨0,fun n => by simp [off n (by omega)]⟩
  | succ d ih =>
    obtain ⟨c,h⟩ := ih (fun n => f (n+1)) (fun n hn => off _ (by omega))
    refine ⟨2*c+(if f 0 then 1 else 0),?_⟩
    intro n
    cases n with
    | zero => cases f 0 <;> simp [Nat.add_mod]
    | succ n =>
      rw [Nat.testBit_succ]
      have div : (2*c+(if f 0 then 1 else 0))/2=c := by cases f 0 <;> simp <;> omega
      rw [div]; exact h n

/-- A single periodic-center, free-site-2 spacetime passes every strip test
and cofinally evades the inferred mask of EVERY left-bounded initial west. -/
theorem escape_all_bounded_wests :
    ∃ s : Config, BoundaryOK altWhite (fun t => Rule30DrivenLeft.L altWhite s t (-1)) ∧
      ∀ y : Config, (∃ d : Nat, ∀ i : Int, i < -(d:Int) → y i=false) →
        ∀ B, ∃ k≥B, inferred altWhite s (4*k) ≠ inferred altWhite y (4*k) := by
  obtain ⟨s,valid,escape⟩ := cofinal_catalogue_escape (fun c => inferred altWhite (coded c))
  refine ⟨s,valid,?_⟩
  intro y ⟨d,out⟩ B
  obtain ⟨c,h⟩ := encode_west d (fun n => y (-(n:Int)-1)) (fun n hn => out _ (by omega))
  have westEq (i : Int) (hi : i<0) : coded c i=y i := by
    unfold coded
    rw [h]
    congr 1
    omega
  obtain ⟨k,hk,ne⟩ := escape c B
  refine ⟨k,hk,?_⟩
  have eq := Rule30DrivenLeft.light_cone (c:=altWhite) (k:=4*k)
    (fun i _ hi => westEq i hi) (4*k) (Nat.le_refl _) (-1) (by omega) (by decide)
  simpa [inferred,eq] using ne


/-- A period-three candidate at actual age two passes its black and same-run
tests over the critical prefix. The first cross-period isolated black refutes it. -/
def clock001 (t : Nat) := decide (t%3=2)

theorem singleton_age_two_crossing :
    let s := cell 2
    let b := clock001
    let l := fun t => Rule30DrivenLeft.L b s t (-1)
    (∀ t<4, b t=true → l t= !b (t+1)) ∧
    (∀ t<3, b t=false → b (t+1)=false → inferred b s t=true → inferred b s (t+1)=true) ∧
    ¬ BoundaryOK b l := by
  refine ⟨?_,?_,?_⟩
  · intro t ht
    rcases (show t=0 ∨ t=1 ∨ t=2 ∨ t=3 by omega) with rfl|rfl|rfl|rfl <;> decide
  · intro t ht
    rcases (show t=0 ∨ t=1 ∨ t=2 by omega) with rfl|rfl|rfl <;> decide
  · intro h
    have impossible := ((boundary_iff _ _).mp h).2.2 1 (by decide) (by decide) (by decide) (by decide)
    exact Bool.noConfusion (show true=false from impossible)

theorem crossing_prefix_realized :
    let y : Config := fun i => if i≤0 then cell 2 i else decide (i=1)
    five y=[false,false,true,false,true] := by decide

end Rule30Submission.CenterTransfer
