import R037
import Ruliology.CellularAutomata.Rule30WhitePad10111
import Ruliology.CellularAutomata.Rule30DrivenPrefix

namespace Rule30Submission.Sparse
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30StripCertificates Rule30WhitePad10111

private def env1 : Nat := 0x2868302aa120302920290022a128222b2868202b2120102220290062a028222b
private def after1 : Nat := 0x1494301552103016101600115214111614941016121020111016009150141116
private def env2 : Nat := 0x2028202820202028202800202020202820282028202000202028002020202028
private def after2 : Nat := 0x1010101010101010101000101010101010101010101000101010001010101010

private def whiteBlack (q : Nat) : List Bool := List.replicate q false ++ [true]

set_option maxRecDepth 8000 in
private theorem cert1 : (wp 10 (fullSet 8) &&& env1=wp 10 (fullSet 8)) ∧
    (image 8 false env1 &&& env1=image 8 false env1) ∧
    (image 8 true env1 &&& after1=image 8 true env1) := by decide +kernel

set_option maxRecDepth 8000 in
private theorem cert2 : (wp 10 after1 &&& env2=wp 10 after1) ∧
    (image 8 false env2 &&& env2=image 8 false env2) ∧
    (image 8 true env2 &&& after2=image 8 true env2) := by decide +kernel

private theorem capture {A U B : Nat} (q : Nat) (late : 10≤q)
    (cert : (wp 10 A &&& U=wp 10 A) ∧ (image 8 false U &&& U=image 8 false U) ∧
      (image 8 true U &&& B=image 8 true U)) :
    Sub (applyWord 8 (whiteBlack q) A) B := by
  rw [whiteBlack,apply_append,←wp_eq,show q=(q-10)+10 by omega,wp_add]
  exact sub_trans (image_mono (sub_trans (wp_mono (sub_of_and cert.1) (q-10))
    (wp_closed (sub_of_and cert.2.1) _)) true) (sub_of_and cert.2.2)

private theorem bits : ∀ n : Fin 256, after2.testBit n.val=true →
    n.val.testBit 0=false ∧ n.val.testBit 1=false ∧ n.val.testBit 2=true := by decide +kernel

private theorem physical (x : Int→Bool) (p : Int) (a q : Nat)
    (w : ∀ s<q,evol x (a+s) p=false) (one : evol x (a+q) p=true) :
    ∀ s,s<(whiteBlack q).length → evol x (a+s) p=(whiteBlack q).getD s false := by
  intro s hs
  by_cases small : s<q
  · rw [w s small]; simp [whiteBlack,List.getD_eq_getElem?_getD,List.getElem?_append_left (l₁:=List.replicate q false) (l₂:=[true]) (by simpa using small),List.getElem?_replicate_of_lt small]
  · have eq : s=q := by simp [whiteBlack] at hs;omega
    subst s
    rw [one];simp [whiteBlack,List.getD_eq_getElem?_getD]

/-- Two white intervals of arbitrary lengths at least ten, each followed
by a black tick, force the literal prefix 001. No initial black, period,
finite seed or prescribed backing cells are required. -/
theorem two_gaps (x : Int→Bool) (p : Int) (a q r : Nat) (hq : 10≤q) (hr : 10≤r)
    (first : ∀ s<q,evol x (a+s) p=false) (hit : evol x (a+q) p=true)
    (second : ∀ s<r,evol x (a+q+1+s) p=false) (last_ : evol x (a+q+1+r) p=true) :
    let t:=a+q+1+r+1
    evol x t (p+1)=false ∧ evol x t (p+2)=false ∧ evol x t (p+3)=true := by
  let u:=Rule30FiniteStrips.encRow x a p 8
  have en:=Rule30FiniteStrips.enc_encRow (x:=x) 8 a p
  have full : (fullSet 8).testBit u=true := by
    unfold fullSet;rw [Nat.testBit_two_pow_sub_one];exact decide_eq_true en.1
  obtain ⟨v,ev,sv⟩:=Rule30FiniteStrips.enc_applyWord (whiteBlack q) a u (fullSet 8) en full (physical x p a q first hit)
  have vgood := capture q hq cert1 v sv
  simp only [whiteBlack,List.length_append,List.length_replicate,List.length_cons,List.length_nil] at ev
  rw [show a+(q+(0+1))=a+q+1 by omega] at ev
  obtain ⟨z,ez,sz⟩:=Rule30FiniteStrips.enc_applyWord (whiteBlack r) (a+q+1) v after1 ev vgood (physical x p _ r second last_)
  obtain ⟨b0,b1,b2⟩:=bits ⟨z,ez.1⟩ (capture r hr cert2 z sz)
  have one:=ez.2 0 (by decide)
  have two:=ez.2 1 (by decide)
  have three:=ez.2 2 (by decide)
  simp only [whiteBlack,List.length_append,List.length_replicate,List.length_cons,List.length_nil] at one two three
  dsimp only
  exact ⟨by simpa [add_assoc] using one.symm.trans b0,
    by simpa [add_assoc] using two.symm.trans b1,by simpa [add_assoc] using three.symm.trans b2⟩

/-- A schedule with at least ten whites between consecutive black ticks.
    After its third listed black the mask can be read from two center bits,
    even when the spacing varies nonperiodically. -/
theorem sparse_mask (x : Int→Bool) (p : Int) (b : Nat→Nat)
    (gap : ∀ n,b n+11≤b (n+1)) (black : ∀ n,evol x (b n) p=true)
    (white : ∀ n t,b n<t → t<b (n+1) → evol x t p=false) (t : Nat) (late : b 2<t) :
    (evol x t p || evol x t (p+1)) = !(evol x (t-1) p || evol x (t-2) p) := by
  classical
  have tall (n : Nat) : n≤b n := by
    induction n with
    | zero => omega
    | succ n ih => have := gap n; omega
  have ex : ∃ i,t≤b (i+3) := ⟨t,by have :=tall (t+3);omega⟩
  let i := Nat.find ex
  have upper : t≤b (i+3) := Nat.find_spec ex
  have lower : b (i+2)<t := by
    cases eq : i with
    | zero => simpa [eq] using late
    | succ k =>
      have lt : k < i := by omega
      have small:=Nat.find_min ex lt
      simpa [eq] using (lt_of_not_ge small : b (k+3)<t)
  let a:=b i+1
  let q:=b (i+1)-a
  let r:=b (i+2)-(b (i+1)+1)
  have one:=gap i
  have two : b (i+1)+11≤b (i+2) := gap (i+1)
  have three : b (i+2)+11≤b (i+3) := gap (i+2)
  have white1 (k : Nat) : b (i+1)<k → k<b (i+2) → evol x k p=false := white (i+1) k
  have white2 (k : Nat) : b (i+2)<k → k<b (i+3) → evol x k p=false := white (i+2) k
  have qlen : a+q=b (i+1) := by dsimp [a,q];omega
  have rlen : a+q+1+r=b (i+2) := by dsimp [a,q,r];omega
  have word:=two_gaps x p a q r (by dsimp [a,q];omega) (by dsimp [r];omega)
    (fun s hs=>white i _ (by dsimp [a];omega) (by omega)) (by rw [qlen];exact black _)
    (fun s hs=>white1 _ (by omega) (by omega)) (by rw [rlen];exact black _)
  simp only [rlen] at word
  let h:=t-(b (i+2)+1)
  have start : b (i+2)+1+h=t := by dsimp [h];omega
  have read:=Arrival.white_read x (b (i+2)+1) p h (fun s hs=>white2 _ (by omega) (by omega))
  rw [start] at read
  by_cases enough : 2≤h
  · have on:=read.mpr ⟨3,by decide,by omega,word.2.2⟩
    rw [on,white2 (t-1) (by omega) (by omega),white2 (t-2) (by omega) (by omega)]
    simp
  · have off : evol x t (p+1)=false := by
      cases bit : evol x t (p+1) with
      | false => rfl
      | true =>
        obtain ⟨j,pos,near,lit⟩:=read.mp bit
        rcases (show j=1 ∨ j=2 by omega) with rfl|rfl
        · simp [word.1] at lit
        · simp [word.2.1] at lit
    rw [off,white2 t lower (by omega)]
    rcases (show t-1=b (i+2) ∨ t-2=b (i+2) by omega) with e|e <;> rw [e,black] <;> simp

private theorem future_black (lo : Nat) : ∃ s,lo≤s ∧ cell s 0=true := by
  by_contra! none
  exact Rule30Prize.no_column_eventually_constant 0 ⟨lo,false,fun t ht=>by simpa using none t ht⟩

private noncomputable def blackFrom (a : Nat) := Nat.find (future_black a)

private noncomputable def visits (N : Nat) : Nat→Nat
  | 0 => blackFrom N
  | i+1 => blackFrom (visits N i+1)

/-- Every proposed singleton center period requires black ticks no more
than ten ticks apart arbitrarily late. -/
theorem nearby_black {T P : Nat} (hp : 0<P)
    (per : ∀ t,T≤t → cell (t+P) 0=cell t 0) (N : Nat) :
    ∃ a b,N≤a ∧ a<b ∧ b≤a+10 ∧ cell a 0=true ∧ cell b 0=true := by
  classical
  by_contra! none
  let b:=visits N
  have spec (a : Nat) : a≤blackFrom a ∧ cell (blackFrom a) 0=true := Nat.find_spec (future_black a)
  have on (n : Nat) : cell (b n) 0=true := by
    cases n with
    | zero => exact (spec N).2
    | succ n => exact (spec (b n+1)).2
  have incr (n : Nat) : b n+1≤b (n+1) := (spec _).1
  have init (n : Nat) : N≤b n := by
    induction n with
    | zero => exact (spec _).1
    | succ n ih => have := incr n;omega
  have gap (n : Nat) : b n+11≤b (n+1) := by
    by_contra! short
    have h:=none (b n) (b (n+1)) (init _) (incr _) (by omega) (on n)
    simp [on] at h
  have empty_ (n t : Nat) (lo : b n<t) (hi : t<b (n+1)) : cell t 0=false := by
    have miss:=Nat.find_min (future_black (b n+1)) hi
    cases val : cell t 0 <;> simp_all
  have decode (t : Nat) (late : b 2<t) : Rule30MaskedJen.orCol 0 t = !(cell (t-1) 0 || cell (t-2) 0) := by
    simpa only [evol_seed,Rule30MaskedJen.orCol,Int.zero_add] using sparse_mask seed 0 b gap
      (by simpa only [evol_seed] using on) (by simpa only [evol_seed] using empty_) t late
  apply Rule30MaskedJen.orCol_not_eventuallyPeriodic 0 ⟨T,P,hp,per⟩
  refine ⟨max (T+2) (b 2+1),P,hp,fun t late=>?_⟩
  change Rule30MaskedJen.orCol 0 (t+P) = Rule30MaskedJen.orCol 0 t
  rw [decode _ (by omega),decode _ (by omega),show t+P-1=t-1+P by omega,show t+P-2=t-2+P by omega,
    per _ (by omega),per _ (by omega)]

end Rule30Submission.Sparse
