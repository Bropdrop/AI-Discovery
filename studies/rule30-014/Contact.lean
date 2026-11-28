import R013
import Ruliology.CellularAutomata.Rule30RightPeriods

namespace Rule30Submission.Contact
open Ruliology.CellularAutomata Rule30Jen Rule30Window Rule30Diagonals Rule30RightPeriods
open Rule30Submission.Eliminate Rule30Submission.Separation

-- s is relative to age H+1. The relevant older cell lies on right diagonal 2s.
def hit (H s : Nat) := R (2*s) ((s+1)+H)

theorem factor (H s : Nat) : D (2*(H+1)) ((H+1)+s)=hit H s := by
  unfold hit D R
  rw [show H+1+s=s+1+H by omega]
  congr 1; omega

private theorem replica (s : Nat) (hs : 1≤s) : R (2*s) (s+1)=false := by
  have e := D_step 0 s
  obtain ⟨v,rfl⟩ : ∃ v, s=v+1 := ⟨s-1,by omega⟩
  rw [D_zero,D_one] at e
  have w : D 2 ((v+1)+1)=false := e
  unfold R D at *
  rw [show (((v+1)+1:Nat):Int)-(2*(v+1):Nat)=(2: Int)-(((v+1)+1:Nat):Int) by omega]
  exact w

theorem before_contact (H J s : Nat) (clock : Per J H) (hs : 1≤s) (before : 2*s≤J) :
    hit H s=false := (per_mono_le before clock (s+1)).trans (replica s hs)

theorem even_contact (H s : Nat) (hs : 1≤s) (clock : Per (2*s-1) H)
    (birth : ¬Per (2*s) H) : hit H s=true := by
  have anti := antiperiod (j:=2*s-1) clock (by simpa [show 2*s-1+1=2*s by omega] using birth) (s+1)
  unfold hit; simpa only [show 2*s-1+1=2*s by omega,replica s hs,Bool.not_false] using anti

def dx (h H t : Nat) := xor (R h (t+H)) (R h t)

private theorem xor_step (a b c d : Bool) :
    xor (xor a ((!b) || c)) (xor d (b || c)) = xor (xor a d) (!c) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem next_increment (J H t : Nat) (clock : Per J H) (birth : ¬Per (J+1) H) :
    dx (J+2) H (t+1)=xor (dx (J+2) H t) (!(R J t)) := by
  unfold dx
  rw [show t+1+H=(t+H)+1 by omega,R_step,R_step J t,antiperiod clock birth,clock]
  exact xor_step _ _ _ _

-- Odd first black depth 2s-1. At times 0,...,s on diagonal 2s-2
-- there is precisely one black, at s-1 (for s>=2).
theorem odd_contact (H s : Nat) (hs : 2≤s) (clock : Per (2*s-2) H)
    (birth : ¬Per (2*s-1) H) : hit H s=xor (R (2*s) H) (s%2==1) := by
  let J := 2*s-2
  have e : J+1=2*s-1 := by dsimp [J]; omega
  have e2 : J+2=2*s := by dsimp [J]; omega
  have recur (t : Nat) : dx (2*s) H (t+1)=xor (dx (2*s) H t) (!(R J t)) := by
    simpa only [e2] using next_increment J H t clock (by simpa only [e] using birth)
  have init : dx (2*s) H 0=R (2*s) H := by simp [dx,R_init (j:=2*s) (by omega)]
  have initialSteps (t : Nat) (ht : t≤s-1) : dx (2*s) H t=xor (R (2*s) H) (t%2==1) := by
    induction t with
    | zero => simpa using init
    | succ t ih =>
      rw [recur,ih (by omega),R_lt (j:=J) (t:=t) (by dsimp [J]; omega)]
      rcases Nat.mod_two_eq_zero_or_one t with h|h <;>
        simp [h,show (t+1)%2=1-t%2 by omega]
  have edge : R J (s-1)=true := by
    have h := R_half (j:=J) (by dsimp [J]; omega)
    simpa only [show (J+1)/2=s-1 by dsimp [J]; omega] using h
  have afterEdge : R J s=false := by
    have h := replica (s-1) (by omega)
    simpa only [show 2*(s-1)=J by dsimp [J]; omega,show s-1+1=s by omega] using h
  have hs1 : dx (2*s) H s=dx (2*s) H (s-1) := by
    simpa only [show s-1+1=s by omega,edge,Bool.not_true,Bool.xor_false] using recur (s-1)
  have last := recur s
  rw [hs1,initialSteps _ le_rfl,afterEdge] at last
  unfold dx at last
  rw [replica s (by omega)] at last
  unfold hit
  rcases Nat.mod_two_eq_zero_or_one s with h|h <;>
    simp_all [show (s-1)%2=1-s%2 by omega]

theorem first_contact_exists (j : Nat) :
    ∃ J, j≤J ∧ J≤2^(j+1)-2 ∧ Per J (2^j) ∧ ¬Per (J+1) (2^j) ∧
      (∀ s, 1≤s → 2*s≤J → hit (2^j) s=false) := by
  obtain ⟨J,lower,upper,iffJ,_⟩ := rows_at_powers_of_two j
  have c := (iffJ J).2 le_rfl
  exact ⟨J,lower,upper,c,fun h => by have := (iffJ (J+1)).1 h; omega,
    fun s hs h => before_contact _ _ _ c hs h⟩

theorem killed (B s : Nat) (hs : 1≤s) (contact : hit B s=true) (k : Nat) (late : s≤k) :
    diagProduct (B+1) k=false := by
  obtain ⟨m,rfl⟩ : ∃ m, k=s+m := ⟨k-s,by omega⟩
  induction m with
  | zero =>
    obtain ⟨v,rfl⟩ : ∃ v, s=v+1 := ⟨s-1,by omega⟩
    simp [diagProduct,factor,contact]
  | succ m ih => simp [diagProduct,ih (by omega)]


private theorem packedR (h t : Nat) :
    R h t = if h≤2*t then (row t t).testBit (2*t-h) else false := by
  by_cases le : h≤2*t
  · rw [ite_eq_left le,row_testBit t t le_rfl]; unfold R; congr 1; omega
  · simpa [le] using R_lt (by omega : 2*t<h)

theorem odd_escape_control :
    Per 14 64 ∧ ¬Per 15 64 ∧ R 16 64=false ∧ hit 64 8=false := by
  have bits : ∀ h : Fin 17, R h.val 64=(h.val==0 || h.val==15) := by
    simp only [packedR]; decide +kernel
  have periodic : Per 14 64 := by
    apply (per_iff_gap 6 14).2
    intro n hn hu
    have h := bits ⟨n,by omega⟩
    change R n 64=(n==0 || n==15) at h
    rw [show (n==0)=false by simp [show n≠0 by omega],show (n==15)=false by simp [show n≠15 by omega]] at h
    exact h
  have birth : ¬Per 15 64 := by
    intro h
    have hb := bits ⟨15,by decide⟩
    have zero := h 0
    simp [R_init (j:=15) (by decide)] at zero
    simp [zero] at hb
  have zero : R 16 64=false := bits ⟨16,by decide⟩
  exact ⟨periodic,birth,zero,by rw [odd_contact 64 8 (by decide) periodic birth,zero]; rfl⟩

private theorem five_clock : Per 5 8 := by
  apply (per_iff_gap 3 5).2
  intro n hn hu
  have test : ∀ k : Fin 6, R k.val 8=(k.val==0) := by simp only [packedR]; decide +kernel
  have h := test ⟨n,by omega⟩
  change R n 8=(n==0) at h
  rw [show (n==0)=false by simp [show n≠0 by omega]] at h
  exact h

-- Complete phase classification at the same spatial site B-2, for ANY age B.
def closed (B w : Nat) := ∀ s<w, right B s ((B:Int)-2)=false

private theorem phase_read (B s : Nat) (small : s≤3) :
    cell (B+s) ((B:Int)-2) = R (s+2) (B%8+s) := by
  have h := (per_mono_le (by omega : s+2≤5) five_clock).mul (B/8) (B%8+s)
  rw [show B%8+s+B/8*8=B+s by omega] at h
  unfold R at h
  rwa [show ((B+s:Nat):Int)-(s+2:Nat)=(B:Int)-2 by omega] at h

theorem three_ticks_iff (B : Nat) : closed B 3 ↔ B%8=5 := by
  have table : ∀ b : Fin 8,
      (∀ k : Fin 3, R (k.val+2) (b.val+k.val)=true) ↔ b.val=5 := by decide +kernel
  have key := table ⟨B%8,by omega⟩
  constructor
  · intro h; apply key.mp; intro k
    have m := h k.val k.isLt
    simpa [right,phase_read B k.val (by omega)] using m
  · intro b k hk
    have m := key.mpr b ⟨k,hk⟩
    simpa [right,phase_read B k (by omega)] using congrArg Bool.not m

theorem no_four_ticks (B : Nat) : ¬closed B 4 := by
  intro h
  have b := (three_ticks_iff B).mp (fun k hk => h k (by omega))
  have m := h 3 (by decide)
  simp [right,phase_read B 3 (by decide),b] at m
  revert m; decide +kernel

theorem shifted_shutter (A B t : Nat) (phase : B%8=5) (x : Int) (east : (B:Int)-2<x)
    (horizon : t≤B+1) : run (mid A) (right B) (pulse x) t 0=false :=
  shutter _ _ _ _ 3 east ((three_ticks_iff B).2 phase) t 0 (by omega) (by omega)


def boundedPacket (B : Nat) (z : Field) := ∀ p, p < -(B:Int) ∨ (B:Int)<p → z p=false

theorem support_after (c r : Gate) (B : Nat) (z : Field) (h : boundedPacket B z) (t : Nat) :
    boundedPacket (B+t) (run c r z t) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    intro p hp
    simp only [run]
    rw [ih (p-1) (by rcases hp with h|h <;> omega),
      ih p (by rcases hp with h|h <;> omega),ih (p+1) (by rcases hp with h|h <;> omega)]
    simp [mix]

theorem carry_edge (A B : Nat) (z : Field) (h : boundedPacket B z) (t : Nat) :
    run (mid A) (right B) z t (-((B+t:Nat):Int))=z (-(B:Int)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    let p : Int := -((B+(t+1):Nat):Int)
    change mix (mid A t p) (right B t p) _ _ _=_
    have old := support_after (mid A) (right B) B z h t
    rw [old (p-1) (Or.inl (by dsimp [p]; omega)),old p (Or.inl (by dsimp [p]; omega)),
      show p+1= -((B+t:Nat):Int) by dsimp [p]; omega,ih]
    simp [mix,right,cell_eq_false_of_lt (B+t) p (by dsimp [p]; omega)]

theorem restart (A B : Nat) (z : Field) (s t : Nat) (p : Int) :
    run (mid (A+s)) (right (B+s)) (run (mid A) (right B) z s) t p=
      run (mid A) (right B) z (s+t) p := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih => simp only [run,ih,mid,right,Nat.add_assoc]; rfl

def silentEdge (A B : Nat) := ∃ z : Field, boundedPacket B z ∧ z (-(B:Int))=true ∧
  ∀ t, run (mid A) (right B) z t 0=false

theorem silent_forward (A B s : Nat) (h : silentEdge A B) : silentEdge (A+s) (B+s) := by
  obtain ⟨z,hz,edge,silent⟩ := h
  exact ⟨run (mid A) (right B) z s,support_after _ _ _ _ hz s,
    (carry_edge A B z hz s).trans edge,fun t => (restart A B z s t 0).trans (silent _)⟩

theorem phase_test (A B : Nat) : ∃ s<8, (B+s)%8=5 ∧
    (silentEdge A B → silentEdge (A+s) (B+s)) ∧
    (∀ (x : Int), ((B+s:Nat):Int)-2<x → ∀ t≤B+s+1,
      run (mid (A+s)) (right (B+s)) (pulse x) t 0=false) := by
  let s := (13-B%8)%8
  have h : (B+s)%8=5 := by dsimp [s]; omega
  exact ⟨s,by dsimp [s]; omega,h,silent_forward A B s,fun x hx t ht => shifted_shutter _ _ _ h _ hx ht⟩

-- The penultimate eastern input loses an additional tick by two-path cancellation.
private theorem vanish_after_two (c r : Gate) (z : Field) (x : Int)
    (gone : ∀ p≤x, run c r z 2 p=false) (k : Nat) (p : Int) (time : p+k≤x) :
    run c r z (2+k) p=false := by
  induction k generalizing p with
  | zero => exact gone p (by omega)
  | succ k ih =>
    change mix (c (2+k) p) (r (2+k) p) (run c r z (2+k) (p-1)) (run c r z (2+k) p) (run c r z (2+k) (p+1))=false
    rw [ih (p-1) (by omega),ih p (by omega),ih (p+1) (by omega)]
    simp [mix]

theorem penultimate (A j : Nat) (large : 3≤j) (young : A+1<2^j+1) :
    let B := 2^j+1
    run (mid A) (right B) (pulse ((B:Int)-1)) (B+1) 0=false := by
  let B : Nat := 2^j+1
  let x : Int := (B:Int)-1
  have shut := two_tick_shutter j large
  have before (k : Nat) (hk : k≤2) (p : Int) (hp : p<x) :
      run (mid A) (right B) (pulse x) k p=false :=
    shutter _ _ ((B:Int)-2) x 2 (by dsimp [x]; omega) shut k p
      (by dsimp [x] at hp; omega) (by dsimp [x] at hp; omega)
  have openG : right B 1 x=true := by
    have h := (per_mono_le (by decide : 2≤5) five_clock)
    have pow : 2^j=(2^(j-3))*8 := by
      rw [show j=(j-3)+3 by omega,Nat.pow_add]; rfl
    have m := h.mul (2^(j-3)) 2
    have bit : R 2 2=false := by decide
    have val : R 2 (B+1)=false := by
      rw [show B+1=2+2^(j-3)*8 by dsimp [B]; omega,m,bit]
    have eq : ((B+1:Nat):Int)-(2:Nat)=x := by dsimp [x]; omega
    unfold R at val
    simp only [right,←eq,val,Bool.not_false]
  have y : A+1<B := young
  have m0 : mid A 0 x=true := by
    simp [mid,Rule30Diagonals.cell_eq_false_of_gt A (x+1) (by dsimp [x]; omega)]
  have m1 : mid A 1 x=true := by
    simp [mid,Rule30Diagonals.cell_eq_false_of_gt (A+1) (x+1) (by dsimp [x]; omega)]
  have same : run (mid A) (right B) (pulse x) 1 x=true := by
    simp [run,mix,pulse,m0,show x-1≠x by omega,show x+1≠x by omega]
  have ahead : run (mid A) (right B) (pulse x) 1 (x+1)=true := by
    simpa using west (mid A) (right B) 1 (x+1)
  have removed : run (mid A) (right B) (pulse x) 2 x=false := by
    change mix (mid A 1 x) (right B 1 x) _ _ _=false
    rw [before 1 (by decide) (x-1) (by omega),same,ahead,m1,openG]; rfl
  have g (p : Int) (hp : p≤x) : run (mid A) (right B) (pulse x) 2 p=false := by
    rcases lt_or_eq_of_le hp with hp|rfl
    · exact before 2 le_rfl _ hp
    · exact removed
  have pos : 1≤B := by dsimp [B]; omega
  have final := vanish_after_two _ _ _ _ g (B-1) 0 (by dsimp [x]; omega)
  simpa only [show 2+(B-1)=B+1 by omega] using final


-- Reachability constraints on a dual packet transported to a later clock phase.
theorem second_west (A B t : Nat) (gap : A+1<B) (z : Field) (hz : boundedPacket B z) :
    run (mid A) (right B) z (t+1) (-((B+t:Nat):Int))=z (-(B:Int)) := by
  let p : Int := -((B+t:Nat):Int)
  change mix (mid A t p) (right B t p) _ _ _=_
  have prior := support_after (mid A) (right B) B z hz t
  have early := cell_eq_false_of_lt (A+t) (p+1) (by dsimp [p]; omega)
  rw [prior (p-1) (Or.inl (by dsimp [p]; omega))]
  simp only [mid,right,early,p,cell_left_edge,Bool.not_true,Bool.not_false,mix,
    Bool.false_and,Bool.true_and,Bool.false_xor,Bool.xor_false,carry_edge _ _ _ hz]

theorem third_west (A B t : Nat) (gap : A+2<B) (z : Field) (hz : boundedPacket B z) :
    run (mid A) (right B) z (t+2) (-((B+t:Nat):Int))=false := by
  let p : Int := -((B+t:Nat):Int)
  change mix (mid A (t+1) p) (right B (t+1) p) _ _ _=false
  have low : p-1= -((B+(t+1):Nat):Int) := by dsimp [p]; omega
  have old : cell (B+(t+1)) p=true := by
    have bit := D_one (B+t)
    unfold D at bit
    simpa only [show (B+t)+1=B+(t+1) by omega,
      show ((1:Nat):Int)-((B+(t+1):Nat):Int)=p by dsimp [p]; omega] using bit
  have early := cell_eq_false_of_lt (A+(t+1)) (p+1) (by dsimp [p]; omega)
  rw [low,carry_edge _ _ _ hz]
  have same : run (mid A) (right B) z (t+1) p=z (-(B:Int)) := second_west A B t (by omega) z hz
  rw [same]
  simp [mid,right,early,old,mix]

theorem first_extra_pair (A j s : Nat) (large : 3≤j) (young : A+1<2^j+1)
    (pos : 1≤s) (ontime : s≤2^j+1) (gate : hit (2^j) s=true) :
    let B := 2^j+1
    run (mid A) (right B) (pulse (B:Int)) (B+1) 0=false ∧
    run (mid A) (right B) (pulse ((B:Int)-1)) (B+1) 0=false := by
  exact ⟨(first_post_edge A j (by omega) (by omega)).trans (killed _ _ pos gate _ ontime),
    penultimate A j large young⟩

private theorem kept (H k : Nat) (openG : ∀ s, 1≤s → s≤k → hit H s=false) :
    diagProduct (H+1) k=true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [diagProduct,factor,openG _ (by omega) le_rfl,ih (fun s hs h => openG s hs (by omega))]
    rfl

theorem counterexample_pulse :
    diagProduct 65 8=true ∧ diagProduct 65 9=false := by
  obtain ⟨per,_,_,open8⟩ := odd_escape_control
  have gate9 : hit 64 9=true := by simp only [hit,packedR]; decide +kernel
  constructor
  · apply kept 64
    intro s hs h
    by_cases e : s=8
    · simpa [e] using open8
    · exact before_contact 64 14 s per hs (by omega)
  · exact killed 64 9 (by decide) gate9 9 le_rfl

theorem four_tick_restart (i j : Nat) (hij : i<j) (large : 3≤j) :
    let A := 2^i+1
    let B := 2^j+1
    (silentEdge A B → silentEdge (A+4) (B+4)) ∧
    (∀ x : Int, ((B+4:Nat):Int)-2<x → ∀ t≤(B+4)+1,
      run (mid (A+4)) (right (B+4)) (pulse x) t 0=false) ∧
    (∀ z, boundedPacket B z →
      run (mid A) (right B) z 4 (-((B+4:Nat):Int))=z (-(B:Int)) ∧
      run (mid A) (right B) z 4 (-((B+4:Nat):Int)+1)=z (-(B:Int)) ∧
      run (mid A) (right B) z 4 (-((B+4:Nat):Int)+2)=false) := by
  let A : Nat := 2^i+1
  let B : Nat := 2^j+1
  have eq : 2^j=2^(j-3)*8 := by rw [show j=(j-3)+3 by omega,Nat.pow_add]; rfl
  have phase : (B+4)%8=5 := by dsimp [B]; omega
  have half : 2^i≤2^(j-1) := Nat.pow_le_pow_right (show 0<2 by decide) (by omega)
  have gap : A+2<B := by
    have big : 4≤2^(j-1) := Nat.pow_le_pow_right (n:=2) (by decide) (show 2≤j-1 by omega)
    have dbl : 2^j=2^(j-1)*2 := by
      conv_lhs => rw [show j=(j-1)+1 by omega,Nat.pow_succ]
    dsimp [A,B]; omega
  refine ⟨silent_forward A B 4,fun x hx t ht => shifted_shutter _ _ _ phase _ hx ht,?_⟩
  intro z hz
  refine ⟨carry_edge A B z hz 4,?_,?_⟩
  · have h := second_west A B 3 (by omega) z hz
    convert h using 2; omega
  · have h := third_west A B 2 gap z hz
    convert h using 2; omega

end Rule30Submission.Contact
