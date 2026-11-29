import R014

namespace Rule30Submission.Cuts
open Ruliology.CellularAutomata Rule30Jen Rule30Window Rule30Diagonals
open Rule30Submission.Eliminate Rule30Submission.Separation Rule30Submission.Contact

abbrev transport (A B : Nat) (z : Field) (t : Nat) := run (mid A) (right B) z t

-- Exact intersection on a single initial input, for arbitrary restart windows.
theorem common_windows (A B : Nat) (z : Field) (windows : Nat → Nat → Prop) :
    (∀ s t, windows s t →
      transport (A+s) (B+s) (transport A B z s) t 0=false) ↔
    (∀ k, (∃ s t, windows s t ∧ k=s+t) → transport A B z k 0=false) := by
  constructor
  · rintro h _ ⟨s,t,win,rfl⟩
    exact (Contact.restart A B z s t 0).symm.trans (h s t win)
  · intro h s t win
    rw [show transport (A+s) (B+s) (transport A B z s) t 0=transport A B z (s+t) 0 from
      Contact.restart A B z s t 0]
    exact h _ ⟨s,t,win,rfl⟩

def wedge (A B s : Nat) (p : Int) (z : Field) :=
  xor (packet (A+s) (B+s) (p+1) && transport A B z s p)
    (packet (A+s) (B+s) p && transport A B z s (p+1))

theorem physical_zero (A B s : Nat) (p : Int) :
    wedge A B s p (packet A B)=false := by
  unfold wedge transport; rw [actual,actual]; simp [Bool.and_comm]

-- At the single chosen site use the other divided difference of the same OR.
def switched (A B s : Nat) (x : Int) (z : Field) : Field := fun p =>
  if p=x then stepAt (mid B) (right A) s (transport A B z s) p
  else transport A B z (s+1) p

private theorem swap_mix (a b c d l i j : Bool) :
    mix (!d) (!a) l i j = xor (mix (!b) (!c) l i j)
      (xor (xor b d && i) (xor a c && j)) := by
  revert a b c d l i j; decide +kernel

theorem single_switch (A B s : Nat) (x : Int) (z : Field) (p : Int) :
    switched A B s x z p=xor (transport A B z (s+1) p) (wedge A B s x z && pulse x p) := by
  by_cases h : p=x
  · subst p
    simp only [switched,ite_true,pulse,decide_true,Bool.and_true,stepAt,mid,right,wedge,packet]
    exact swap_mix _ _ _ _ _ _ _
  · simp [switched,h,pulse]

private theorem distributes (c r l m n L M N : Bool) :
    mix c r (xor l L) (xor m M) (xor n N)=xor (mix c r l m n) (mix c r L M N) := by
  revert c r l m n L M N; decide +kernel

private theorem variation (c r : Gate) (z h : Field) (b : Bool) (t : Nat) (p : Int) :
    run c r (fun x => xor (z x) (b && h x)) t p =
    xor (run c r z t p) (b && run c r h t p) := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    simp only [run,ih]
    cases b <;> simp only [Bool.false_and,Bool.true_and,Bool.xor_false,distributes]

def switchRead (A B s n : Nat) (z : Field) :=
  transport (A+(s+1)) (B+(s+1)) (switched A B s (-(n:Int)) z) n 0

theorem bond_readout (A B s n : Nat) (z : Field) :
    switchRead A B s n z=xor (transport A B z ((s+1)+n) 0) (wedge A B s (-(n:Int)) z) := by
  have f := funext (single_switch A B s (-(n:Int)) z)
  unfold switchRead transport
  rw [f,variation,Contact.restart]
  have one : run (mid (A+(s+1))) (right (B+(s+1))) (pulse (-(n:Int))) n 0=true := by
    simpa only [zero_sub] using west (mid (A+(s+1))) (right (B+(s+1))) n 0
  rw [one,Bool.and_true]

-- A window-independent exterior check. The old D3 and D4 pin the bond to 01.
private theorem d2 (k : Nat) : D 2 (k+2)=false := by
  have step := D_step 0 (k+1)
  rw [D_zero,D_one] at step
  exact step

private theorem d3_even (k : Nat) : D 3 (2*k+2)=false := by
  induction k with
  | zero => decide
  | succ k ih =>
    have a := D_step 1 (2*k+2)
    have b := D_step 1 (2*k+3)
    rw [D_one,d2,ih] at a
    rw [D_one,show D 2 (2*k+3)=false from d2 (2*k+1),a] at b
    rw [show 2*(k+1)+2=2*k+3+1 by omega]; exact b

private theorem d4 (k : Nat) : D 4 (k+4)=true := by
  induction k with
  | zero => decide
  | succ k ih =>
    have step := D_step 2 (k+4)
    rw [show D 2 (k+4)=false from d2 (k+2),ih,Bool.or_true] at step
    exact step

theorem exterior_cut (A B : Nat) (odd : B%2=1) (gap : A+4<B) (z : Field) :
    wedge A B 1 (-(B:Int)+2) z =
    xor (z (-(B:Int)+1)) (xor (z (-(B:Int)+2)) (z (-(B:Int)+3))) := by
  let x := -(B:Int)+2
  have w1 (p : Int) (hp : p≤x+1) : cell (A+1) p=false := cell_eq_false_of_lt _ _ (by dsimp [x] at hp; omega)
  have e : cell (B+1) x=false := by
    have h := d3_even (B/2)
    rw [show 2*(B/2)+2=B+1 by omega] at h
    unfold D at h
    simpa only [show ((3:Nat):Int)-((B+1:Nat):Int)=x by dsimp [x]; omega] using h
  have f : cell (B+1) (x+1)=true := by
    have h := d4 (B-3)
    rw [show B-3+4=B+1 by omega] at h
    unfold D at h
    simpa only [show ((4:Nat):Int)-((B+1:Nat):Int)=x+1 by dsimp [x]; omega] using h
  have q : cell B x=false := by
    have h := d2 (B-2)
    rw [show B-2+2=B by omega] at h
    simpa only [D,show ((2:Nat):Int)-(B:Int)=x by dsimp [x]; omega] using h
  have y := cell_eq_false_of_lt A (x+1) (by dsimp [x]; omega)
  change wedge A B 1 x z=_
  simp only [wedge,packet,w1 x (by omega),w1 (x+1) le_rfl,e,f,
    Bool.false_xor,Bool.true_and,Bool.false_and,Bool.xor_false]
  simp only [transport,run,mid,right,Nat.add_zero,y,q,Bool.not_false,mix,Bool.true_and]
  rw [show x-1= -(B:Int)+1 by dsimp [x]; omega,show x+1= -(B:Int)+3 by dsimp [x]; omega]


-- Future choices can vary by position and time.
def middleG (A B : Nat) (g : Gate) : Gate := fun t p =>
  if g t p then mid B t p else mid A t p
def rightG (A B : Nat) (g : Gate) : Gate := fun t p =>
  if g t p then right A t p else right B t p

theorem actual_all_choices (A B : Nat) (g : Gate) (t : Nat) (p : Int) :
    run (middleG A B g) (rightG A B g) (packet A B) t p=packet (A+t) (B+t) p := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    simp only [run,ih,middleG,rightG]
    have ordinary := actual A B (t+1) p
    simp only [run,actual] at ordinary
    cases e : g t p
    · exact ordinary
    · simp only [ite_true]
      rw [←ordinary]
      have id := swap_mix (cell (A+t) p) (cell (A+t) (p+1)) (cell (B+t) p) (cell (B+t) (p+1))
        (packet (A+t) (B+t) (p-1)) (packet (A+t) (B+t) p) (packet (A+t) (B+t) (p+1))
      simpa [mid,right,packet,Bool.and_comm] using id

def inward (r : Gate) (x : Int) : Nat → Bool
  | 0 => true
  | k+1 => r k (x-((k+1:Nat):Int)) && inward r x k

theorem fastest (c r : Gate) (x : Int) (n : Nat) :
    run c r (pulse x) n (x-n)=inward r x n := by
  induction n with
  | zero => simp [run,pulse,inward]
  | succ k ih =>
    let p := x-((k+1:Nat):Int)
    change mix (c k p) (r k p) _ _ _=_
    rw [cone c r x k (p-1) (Or.inr (by dsimp [p]; omega)),cone c r x k p (Or.inr (by dsimp [p]; omega)),
      show p+1=x-k by dsimp [p]; omega,ih]
    simp [mix,inward,p]

theorem inward_iff (r : Gate) (x : Int) (n : Nat) :
    inward r x n=true ↔ ∀ k<n, r k (x-((k+1:Nat):Int))=true := by
  induction n with
  | zero => simp [inward]
  | succ n ih =>
    rw [inward,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨last,prev⟩ k hk
      rcases Nat.lt_or_eq_of_le (by omega : k≤n) with h|rfl
      · exact prev k h
      · exact last
    · intro h; exact ⟨h n (by omega),fun k hk => h k (by omega)⟩

def maximal (A : Nat) : Gate := fun t p => right A t p

-- The fastest inward route is attainable exactly when no gate has two black centers.
theorem eastern_visibility (A B n : Nat) :
    (∃ g : Gate, run (middleG A B g) (rightG A B g) (pulse (n:Int)) n 0=true) ↔
    ∀ k<n, Bool.not ((cell (A+k) ((n:Int)-(k+1:Nat))) && (cell (B+k) ((n:Int)-(k+1:Nat))))=true := by
  have read (g : Gate) : run (middleG A B g) (rightG A B g) (pulse (n:Int)) n 0=
      inward (rightG A B g) (n:Int) n := by simpa only [Int.sub_self] using fastest (middleG A B g) (rightG A B g) (n:Int) n
  constructor
  · rintro ⟨g,hit⟩ k hk
    rw [read,inward_iff] at hit
    have h := hit k hk
    unfold rightG right at h
    split at h <;> cases a : cell (A+k) ((n:Int)-(k+1:Nat)) <;>
      cases b : cell (B+k) ((n:Int)-(k+1:Nat)) <;> simp_all
  · intro path
    refine ⟨maximal A,?_⟩
    rw [read,inward_iff]
    intro k hk
    have h := path k hk
    simp only [rightG,maximal,right]
    have choose (a b : Bool) (ok : Bool.not (a && b)=true) :
        (if (!a)=true then !a else !b)=true := by revert a b; decide +kernel
    exact choose _ _ h

-- XOR of two readings with identical tails pulls back a single bond row, weighted
-- by the exact impulse response. This holds on arbitrary original trial packets.
theorem cut_pullback (A B s : Nat) (x : Int) (z : Field) (c r : Gate) (n : Nat) :
    xor (run c r (switched A B s x z) n 0)
        (run c r (transport A B z (s+1)) n 0)=
      (wedge A B s x z && run c r (pulse x) n 0) := by
  rw [funext (single_switch A B s x z),variation]
  cases run c r (transport A B z (s+1)) n 0 <;>
    cases wedge A B s x z <;> cases run c r (pulse x) n 0 <;> rfl

def edgeTaps := [2,3,5,6,7,8,11,12,15,17]

-- A single extra spatial check separates at the western light-cone bound.
theorem augmented_coeff (x : Int) (lo : -17≤x) (hi : x≤17) :
    xor (response 5 17 edgeTaps x) (wedge 5 17 1 (-15) (pulse x))=decide (x=(-17)) := by
  have table : ∀ k : Fin 35, packedResponse 64 5 17 (47+k.val) edgeTaps=
      decide (k.val≤3) := by decide +kernel
  let k : Fin 35 := ⟨(x+17).toNat,by omega⟩
  have h := table k
  rw [read_response] at h
  · have eq : ((47+k.val:Nat):Int)-((64:Nat):Int)=x := by dsimp [k]; omega
    rw [eq] at h
    have hs : response 5 17 edgeTaps x=decide (k.val≤3) := h
    have w := exterior_cut 5 17 (by decide) (by decide) (pulse x)
    change wedge 5 17 1 (-15) (pulse x) =
      xor (pulse x (-16)) (xor (pulse x (-15)) (pulse x (-14))) at w
    rw [hs,w]
    simp only [pulse]
    dsimp only [k]
    by_cases a : x= -17 <;> by_cases b : -16=x <;> by_cases c : -15=x <;> by_cases d : -14=x <;>
      simp_all <;> omega
  · intro t ht; simp [edgeTaps] at ht; omega

theorem earlier_trial_rejected :
    wedge 5 17 1 (-15) (trials 64 [47,48,70])=true := by
  exact (exterior_cut 5 17 (by decide) (by decide) _).trans (by decide +kernel)

theorem actual_readout : selected 5 17 edgeTaps=true := by
  have bit (a : Nat) : cell a 0=(row a a).testBit a := by
    simpa using (row_testBit a a le_rfl a).symm
  simp only [selected,bit]
  decide +kernel

-- Exact one-step elimination of arbitrary finite sets of spatial switches.
-- A bounded cone can meet only finitely many switches at each tick.
def addF (f g : Field) : Field := fun p => xor (f p) (g p)

def accumulate (A B : Nat) (z : Field) : List Int → Field → Field
  | [], y => y
  | p::ps, y => accumulate A B z ps
      (if wedge A B 0 p z then addF y (pulse p) else y)

def varied (A B : Nat) (z : Field) (sites : List Int) :=
  accumulate A B z sites (transport A B z 1)

private theorem acc_at (A B : Nat) (z y : Field) (sites : List Int) (p : Int) :
    accumulate A B z sites y p =
      xor (y p) (wedge A B 0 p z && parity (fun x => pulse x p) sites) := by
  induction sites generalizing y with
  | nil => simp [accumulate,parity]
  | cons x xs ih =>
    rw [accumulate,ih]
    by_cases e : p=x
    · subst p
      cases wedge A B 0 x z <;> simp [pulse,parity,addF]
    · cases wedge A B 0 x z <;> simp [parity,pulse,e,addF]

theorem varied_is_switch (A B : Nat) (z : Field) (sites : List Int) (p : Int) :
    varied A B z sites p = if parity (fun x => pulse x p) sites then
      stepAt (mid B) (right A) 0 z p else transport A B z 1 p := by
  rw [varied,acc_at]
  have single := single_switch A B 0 p z p
  simp only [switched,ite_true,pulse,decide_true,Bool.and_true] at single
  change stepAt (mid B) (right A) 0 z p = xor (transport A B z 1 p) (wedge A B 0 p z) at single
  cases parity (fun x => pulse x p) sites <;> simp [single]

theorem remove_switches (A B : Nat) (z : Field) (K : Field → Prop)
    (closed : ∀ f g, K f → K g → K (addF f g)) :
    (∀ sites, K (varied A B z sites)) ↔
    K (transport A B z 1) ∧ ∀ p, wedge A B 0 p z=true → K (pulse p) := by
  let y := transport A B z 1
  constructor
  · intro h
    have base : K y := h []
    refine ⟨base,?_⟩
    intro p w
    have both := h [p]
    change K (accumulate A B z [p] y) at both
    simp only [accumulate,w,ite_true] at both
    have sum := closed y (addF y (pulse p)) base both
    have eq : addF y (addF y (pulse p))=pulse p := by funext x; simp [addF]
    rwa [eq] at sum
  · rintro ⟨base,checks⟩ sites
    have aux (ps : List Int) (f : Field) (hf : K f) : K (accumulate A B z ps f) := by
      induction ps generalizing f with
      | nil => exact hf
      | cons p ps ih =>
        apply ih
        cases w : wedge A B 0 p z
        · exact hf
        · exact closed _ _ hf (checks p w)
    exact aux sites y base

def kernelThrough (A B : Nat) : Nat → Field → Prop
  | 0,z => z 0=false
  | n+1,z => z 0=false ∧ ∀ sites, kernelThrough (A+1) (B+1) n (varied A B z sites)

private theorem varied_add (A B : Nat) (z h : Field) (sites : List Int) :
    varied A B (addF z h) sites=addF (varied A B z sites) (varied A B h sites) := by
  funext p
  simp only [addF,varied_is_switch]
  cases v : parity (fun x => pulse x p) sites <;>
    simp only [Bool.false_eq_true,ite_false,ite_true,stepAt,addF,transport,run,distributes]

theorem kernel_closed (A B n : Nat) (f g : Field) (hf : kernelThrough A B n f)
    (hg : kernelThrough A B n g) : kernelThrough A B n (addF f g) := by
  induction n generalizing A B f g with
  | zero => simp_all [kernelThrough,addF]
  | succ n ih =>
    constructor
    · simp [addF,hf.1,hg.1]
    · intro sites; rw [varied_add]; exact ih _ _ _ _ (hf.2 sites) (hg.2 sites)

theorem kernel_recursion (A B n : Nat) (z : Field) :
    kernelThrough A B (n+1) z ↔ z 0=false ∧
      kernelThrough (A+1) (B+1) n (transport A B z 1) ∧
      ∀ p, wedge A B 0 p z=true → kernelThrough (A+1) (B+1) n (pulse p) := by
  exact and_congr_right fun _ => remove_switches _ _ _ _ (kernel_closed _ _ n)

theorem physical_kernel (A B n : Nat) :
    kernelThrough A B n (packet A B) ↔ ∀ k≤n, packet (A+k) (B+k) 0=false := by
  induction n generalizing A B with
  | zero => simp [kernelThrough]
  | succ n ih =>
    rw [kernel_recursion]
    simp only [physical_zero,Bool.false_eq_true,false_implies,implies_true,and_true,transport]
    have next : run (mid A) (right B) (packet A B) 1=packet (A+1) (B+1) := funext (actual A B 1)
    rw [next,ih]
    constructor
    · rintro ⟨zero,rest⟩ k hk
      cases k with
      | zero => exact zero
      | succ k => simpa only [Nat.add_right_comm A 1 k,Nat.add_right_comm B 1 k,Nat.add_assoc] using rest k (by omega)
    · intro h
      exact ⟨h 0 (by omega),fun k hk => by
        simpa only [Nat.add_right_comm A 1 k,Nat.add_right_comm B 1 k,Nat.add_assoc] using h (k+1) (by omega)⟩


def eastTaps := [5,8,9]

private theorem east_wedge (z : Field) : wedge 3 9 6 1 z=transport 3 9 z 6 1 := by
  have bits : packet 9 15 (1+1)=true ∧ packet 9 15 1=false := by decide +kernel
  change xor (packet 9 15 (1+1) && _) (packet 9 15 1 && _)=_
  rw [bits.1,bits.2]; simp

theorem eastern_control_gate :
    (∃ g : Gate, run (middleG 10 16 g) (rightG 10 16 g) (pulse 1) 1 0=true) ∧
    run (mid 10) (right 16) (pulse 1) 1 0=false := by
  constructor
  · apply (eastern_visibility 10 16 1).2
    intro k hk
    have e : k=0 := by omega
    subst k; decide +kernel
  · decide +kernel

theorem eastern_certificate (x : Int) (lo : -9≤x) (hi : x≤9) :
    xor (response 3 9 eastTaps x) (wedge 3 9 6 1 (pulse x))=decide (x=(-9)) := by
  have table : ∀ k : Fin 19, xor (packedResponse 64 3 9 (55+k.val) eastTaps)
      ((word 64 3 9 (55+k.val) 6).testBit 65)=decide (k.val=0) := by decide +kernel
  let k : Fin 19 := ⟨(x+9).toNat,by omega⟩
  have h := table k
  have age (t : Nat) (ht : t∈eastTaps) : 3+t≤64 ∧ 9+t≤64 := by simp [eastTaps] at ht; omega
  rw [read_response _ _ _ _ _ age,
    word_sound 64 3 9 (55+k.val) 6 65 (by decide) (by decide) (by decide)] at h
  have eq : ((55+k.val:Nat):Int)-((64:Nat):Int)=x := by dsimp [k]; omega
  rw [eq] at h
  rw [east_wedge]
  apply h.trans
  apply decide_eq_decide.mpr
  dsimp [k]; omega

theorem eastern_actual : selected 3 9 eastTaps=true := by
  have bit (a : Nat) : cell a 0=(row a a).testBit a := by simpa using (row_testBit a a le_rfl a).symm
  simp only [selected,bit]
  decide +kernel

theorem early_invisible (A B t : Nat) (g : Gate) (early : t<B) :
    run (middleG A B g) (rightG A B g) (pulse (-(B:Int))) t 0=false :=
  cone _ _ _ _ _ (Or.inl (by omega))

end Rule30Submission.Cuts
