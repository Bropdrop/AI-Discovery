import Ruliology.CellularAutomata.Rule30RunEnvelopes
import Ruliology.CellularAutomata.Rule30WordRotation

namespace Rule30Submission.BlockGrammar
open Ruliology.CellularAutomata Rule30StripCertificates Rule30RunEnvelopes

/-- true selects 00000011, false selects 00000000001. -/
def block : Bool → List Bool
  | true => [false,false,false,false,false,false,true,true]
  | false => [false,false,false,false,false,false,false,false,false,false,true]

def blocks : List Bool → List Bool
  | [] => []
  | b::bs => block b ++ blocks bs

private def region : Bool→Nat
  | true => 0xa082a08220808082
  | false => 0x1010101010101010

private abbrev submask (A B : Nat) := A &&& B = A
private theorem submask_sound {A B : Nat} (h : submask A B) : Sub A B := by
  intro i hi
  have eq := congrArg (fun n : Nat => n.testBit i) h
  simpa [Nat.testBit_and,hi] using eq

set_option maxRecDepth 8000 in
private theorem anchor : Sub (applyWord 6 (block true ++ block false) (fullSet 6)) (region false) :=
  submask_sound (by decide +kernel)

private theorem exit_block (b h : Bool) : Sub (applyWord 6 (block b) (region h)) (region b) := by
  apply submask_sound
  cases b <;> cases h <;> decide +kernel

/-- The previous block sets the first two mask bits. All subsequent
bits of this block are one once inside the two invariant regions. -/
private theorem responses (b h : Bool) (i : Fin (block b).length) :
    ((block b).getD i.val false || colConst 6 (applyWord 6 ((block b).take i.val) (region h))
       (h || decide (2 ≤ i.val))) = true := by
  revert i
  cases b <;> cases h <;> decide +kernel

private def finalMode : List Bool → Bool → Bool
  | [],h => h
  | b::bs,_ => finalMode bs b

private theorem exit_blocks (bs : List Bool) (h : Bool) :
    Sub (applyWord 6 (blocks bs) (region h)) (region (finalMode bs h)) := by
  induction bs generalizing h with
  | nil => exact sub_refl _
  | cons b bs ih =>
    change Sub (applyWord 6 (block b ++ blocks bs) _) _
    rw [apply_append]
    exact sub_trans (word_mono 6 (exit_block b h) _) (ih b)

private def Profile (w : List Bool) (S : Nat) := ∀ i,i<w.length → w.getD i false=true ∨
  ∃ b : Bool, colConst 6 (applyWord 6 (w.take i) S) b = true

private theorem col_mono {A B : Nat} (h : Sub A B) {b : Bool}
    (col : colConst 6 B b = true) : colConst 6 A b=true := by
  apply colConst_of_forall
  intro s hs has
  have h' := allBelow_spec col s hs
  simpa [h s has] using h'

private theorem read_all (bs : List Bool) (h : Bool) : Profile (blocks bs) (region h) := by
  induction bs generalizing h with
  | nil => intro i hi; exact False.elim (Nat.not_lt_zero _ hi)
  | cons b bs ih =>
    intro i hi
    change i < (block b ++ blocks bs).length at hi
    change (block b ++ blocks bs).getD i false=true ∨ _
    by_cases early : i<(block b).length
    · have hc := (Bool.or_eq_true_iff.mp (responses b h ⟨i,early⟩))
      have result : (block b).getD i false=true ∨ ∃ c:Bool,
          colConst 6 (applyWord 6 ((block b).take i) (region h)) c=true :=
        hc.elim Or.inl (fun e=>Or.inr ⟨_,e⟩)
      simpa [blocks,List.getD_eq_getElem?_getD,List.getElem?_append_left early,
        List.take_append_of_le_length (by omega : i≤(block b).length)] using result
    · have til : i-(block b).length < (blocks bs).length := by simp at hi;omega
      rcases ih b _ til with lit | ⟨color,col⟩
      · left
        simpa only [List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega :
          (block b).length ≤ i)] using lit
      · right
        refine ⟨color,?_⟩
        rw [blocks,List.take_append,List.take_of_length_le (by omega : (block b).length ≤ i),apply_append]
        exact col_mono (word_mono 6 (exit_block b h) _) col

private theorem full_closed (w : List Bool) : Sub (applyWord 6 w (fullSet 6)) (fullSet 6) := by
  induction w with
  | nil => exact sub_refl _
  | cons b w ih =>
    have first : Sub (image 6 b (fullSet 6)) (fullSet 6) := by
      apply imageAux_forall 6 b (fullSet 6) (fun y=>(fullSet 6).testBit y=true) _ (2^6) (by omega)
      intro s hs _ z
      rw [fullSet,Nat.testBit_two_pow_sub_one]
      exact decide_eq_true (stripStep_lt 6 b z s)
    exact sub_trans (word_mono 6 first _) ih

/-- Every mixed cycle can be read from an A→B transition. An arbitrary finite
continuation, with arbitrary order and multiplicity of both block types, has
a six-eastern-site locking certificate after just one complete period. -/
theorem certificate (bs : List Bool) : stripCert (blocks (true::false::bs)) 6 1 = true := by
  let w:=blocks (true::false::bs)
  let S:=applyWord 6 w (fullSet 6)
  have enter : Sub S (region (finalMode bs false)) := by
    change Sub (applyWord 6 (block true ++ (block false ++ blocks bs)) _) _
    rw [←List.append_assoc,apply_append]
    exact sub_trans (word_mono 6 anchor _) (exit_blocks bs false)
  change (subsetB 6 (applyWord 6 w S) S && _) = true
  apply Bool.and_eq_true_iff.mpr
  refine ⟨subsetB_of_sub (word_mono 6 (full_closed w) w),List.all_eq_true.mpr ?_⟩
  intro i hi
  have lt:=List.mem_range.mp hi
  rcases read_all (true::false::bs) (finalMode bs false) i lt with on | ⟨color,yes⟩
  · rw [on];rfl
  · have at_:=col_mono (word_mono 6 enter (w.take i)) yes
    change (w.getD i false || colConst 6 (applyWord 6 (w.take i) S) false ||
      colConst 6 (applyWord 6 (w.take i) S) true)=true
    cases color <;> rw [at_] <;> simp

theorem singleton_exclusion (bs : List Bool) :
    ¬ EventuallyWord (blocks (true::false::bs)) :=
  not_eventually_word_strip _ 6 1 (by decide) (by simp [blocks,block]) (certificate bs)

/-- The same mixing freedom applies at every observation site of a genuine
configuration with a leftmost black cell, after every finite transient. -/
theorem finite_left_exclusion (bs : List Bool) (x : Int→Bool) (lo i : Int)
    (on : x lo=true) (empty_ : ∀p,p<lo → x p=false) :
    ¬Rule30FiniteStrips.EventuallyWord x i (blocks (true::false::bs)) :=
  Rule30FiniteStrips.not_eventually_word_strip on empty_ i _ 6 1 (by decide)
    (by simp [blocks,block]) (certificate bs)

theorem blocks_append (a b : List Bool) : blocks (a++b)=blocks a ++ blocks b := by
  induction a with
  | nil => rfl
  | cons h a ih => simp only [List.cons_append,blocks,ih,List.append_assoc]

theorem transition (c : List Bool) (found : false∈c) :
    ∃ p s,true::c=p++true::false::s := by
  induction c with
  | nil => simp at found
  | cons h c ih =>
    cases h with
    | false => exact ⟨[],c,rfl⟩
    | true =>
      obtain ⟨p,s,eq⟩:=ih (by simpa using found)
      exact ⟨true::p,s,congrArg (List.cons true) eq⟩

private theorem swap {x : Int→Bool} {i : Int} {a b : List Bool}
    (pos : 0<(blocks (a++b)).length)
    (run : Rule30FiniteStrips.EventuallyWord x i (blocks (a++b))) :
    Rule30FiniteStrips.EventuallyWord x i (blocks (b++a)) := by
  rw [blocks_append] at *
  exact Rule30WordRotation.eventuallyWord_swap pos run

/-- All mixtures with at least one of each generator. Neither the number nor
the order of the two blocks nor the proposed clock onset is restricted. -/
theorem mixed_exclusion (bs : List Bool) (hasA : true∈bs) (hasB : false∈bs)
    (x : Int→Bool) (lo i : Int) (on : x lo=true) (empty_ : ∀p,p<lo → x p=false) :
    ¬Rule30FiniteStrips.EventuallyWord x i (blocks bs) := by
  obtain ⟨p,q,rfl⟩:=List.append_of_mem hasA
  have found : false∈q++p := by
    simp only [List.mem_append,List.mem_cons] at hasB ⊢
    rcases hasB with h | h | h
    · exact Or.inr h
    · contradiction
    · exact Or.inl h
  intro run
  have one := swap (a:=p) (b:=true::q) (by simp only [blocks_append,blocks,block,List.length_append,List.length_cons,List.length_nil]; omega) run
  obtain ⟨s,t,cut⟩:=transition (q++p) found
  change Rule30FiniteStrips.EventuallyWord x i (blocks (true::(q++p))) at one
  rw [cut] at one
  have two:=swap (a:=s) (b:=true::false::t) (by simp only [blocks_append,blocks,block,List.length_append,List.length_cons,List.length_nil]; omega) one
  exact finite_left_exclusion (t++s) x lo i on empty_ two

end Rule30Submission.BlockGrammar
