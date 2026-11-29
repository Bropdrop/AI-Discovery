import Suffix
import ReturnCount
import RingLift

namespace Rule30Submission.PulseMass
open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30StripCertificates
open Rule30Submission.WordSuffix

/-- Independent suffix test. The only terminal row considered is the infinite
white row, without reference to the singleton or a proposed driver. -/
def VacuumWord {k : Nat} (w : Word k) : Prop :=
  ∃ v : Int→Bool,(VacuumTree.F^[k]) v=VacuumTree.white ∧ ∀i : Fin k,evol v i.val 0=w i

noncomputable def allowed {k m : Nat} (cut : k≤m) : Finset (Word m) := by
  classical
  exact Finset.univ.filter (fun w=>VacuumWord (last cut w))

private theorem allowed_iff {m k : Nat} (cut : k≤m) (w : Word m) :
    w∈allowed cut ↔ VacuumWord (last cut w) := by classical simp [allowed]

/-- Relative to ALL binary pulses of length m, at most 34/2^n pass the
depth-5n test. This is a property of an orbit-independent vocabulary. -/
theorem fraction (m n : Nat) (cut : 5*n≤m) : 2^n*(allowed cut).card ≤ 34*2^m := by
  classical
  obtain ⟨rows,card,exact_⟩ := ReturnCount.actual n 0
  let read_ (v : Int→Bool) (i : Fin (5*n)) := evol v i.val 0
  let S := rows.image read_
  have valid (w : Word m) (ok : w∈allowed cut) : last cut w∈S := by
    obtain ⟨v,final_,bits⟩ := (allowed_iff cut w).mp ok
    exact Finset.mem_image.mpr ⟨v,(exact_ v).mpr (by simpa using final_),funext bits⟩
  have lim := WordSuffix.count cut (allowed cut) S valid
  have sizeS : S.card≤34*16^n := Finset.card_image_le.trans (by simpa using card)
  calc
    2^n*(allowed cut).card ≤ 2^n*(2^(m-5*n)*(34*16^n)) := by
      gcongr; exact lim.trans (Nat.mul_le_mul_left _ sizeS)
    _ = 34*(2^(m-5*n)*32^n) := by rw [show 32^n=2^n*16^n by rw [← Nat.mul_pow]]; ring
    _ = 34*2^m := by
      rw [show 32^n=2^(5*n) by rw [Nat.pow_mul],←Nat.pow_add,Nat.sub_add_cancel cut]

/-- Any proposed eventual singleton clock of this white-padded shape passes
the same independently defined suffix test, at every available depth. -/
theorem necessary (r m k : Nat) (cut : k≤m) (wide : 10*m+11≤r)
    (fits : RingWindow.width k≤m) (w : Word m) (hit : ∃i,w i=true)
    (candidate : EventuallyWord (List.replicate r false ++ List.ofFn w)) :
    w∈allowed cut := by
  classical
  obtain ⟨a,clock⟩ := candidate
  let L:=r+m
  let word_:=List.replicate r false ++ List.ofFn w
  have len : word_.length=L := by simp [word_,L]
  change ∀t,a≤t → cell t 0=word_.getD ((t-a)%word_.length) false at clock
  have period (t : Nat) (late : a≤t) : cell (t+(r+m)) 0=cell t 0 := by
    rw [clock _ (by omega),clock _ late,len,show t+(r+m)-a=(t-a)+L by dsimp [L];omega,Nat.add_mod_right]
  have tick (q : Nat) (lt : q<L) : cell (a+q) 0=word_.getD q false := by
    rw [clock _ (by omega),len,show a+q-a=q by omega,Nat.mod_eq_of_lt lt]
  have white (q : Nat) (lt : q<r) : cell (a+q) 0=false := by
    rw [tick q (by dsimp [L];omega)]
    simp [word_,List.getD_eq_getElem?_getD,List.getElem?_append_left (l₁:=List.replicate r false) (l₂:=List.ofFn w) (by simpa using lt),List.getElem?_replicate_of_lt lt]
  have pulse (i : Fin m) : cell (a+r+i.val) 0=w i := by
    rw [Nat.add_assoc,tick (r+i.val) (by dsimp [L]; omega)]
    simp [word_,List.getD_eq_getElem?_getD]
  let fired (s : Nat) := ∃ hi:s<m,w ⟨s,hi⟩=true
  obtain ⟨i,e⟩:=hit
  have exists_ : ∃s,fired s := ⟨i.val,i.isLt,e⟩
  let s:=Nat.find exists_
  obtain ⟨hi,on⟩:=Nat.find_spec exists_
  have small : s<m := hi
  have before (q : Nat) (less : q<r+s) : cell (a+q) 0=false := by
    by_cases short_ : q<r
    · exact white _ short_
    · let j:Fin m:=⟨q-r,by omega⟩
      rw [show a+q=a+r+j.val by dsimp [j];omega,pulse j]
      cases b : w j with
      | false => rfl
      | true => exact False.elim (Nat.find_min exists_ (show q-r<s by omega) ⟨j.isLt,b⟩)
  have fire : cell (a+(r+s)) 0=true := by rw [←Nat.add_assoc,pulse ⟨s,small⟩]; exact on
  obtain ⟨j,lo,lb,_,_,east⟩:=EastBand.singleton_cycles a r m s small wide period before fire 1
  simp only [Nat.one_mul] at east
  let U:=a+(r+m)-k
  let u (t j : Nat):=cell (U+t) j
  have finalAge : U+k=a+(r+m) := by dsimp [U];omega
  have zero_ (z : Nat) (bound : z≤RingWindow.width k+1) : u k z=false := by
    change cell (U+k) _=false
    rw [finalAge]
    cases z with
    | zero => simpa using (period a le_rfl).trans (by simpa using white 0 (by omega))
    | succ z => exact east _ (by omega) (by omega)
  obtain ⟨v,final_,records⟩:=RingLift.lift u k (by
    intro t ht z
    change rule (cell (U+t) (((z+1:Nat):Int)-1)) (cell (U+t) ((z+1:Nat):Int))
      (cell (U+t) (((z+1:Nat):Int)+1)) = _
    rw [show ((z+1:Nat):Int)-1=(z:Int) by omega,show ((z+1:Nat):Int)+1=((z+2:Nat):Int) by omega]) zero_
  apply (allowed_iff _ _).mpr
  refine ⟨v,final_,fun i=>?_⟩
  rw [records _ i.isLt.le]
  change cell (U+i.val) 0=w ⟨m-k+i.val,by omega⟩
  rw [show U+i.val=a+r+(m-k+i.val) by dsimp [U];omega,pulse ⟨m-k+i.val,by omega⟩]

/-- Explicit dyadic density bound, uniform over the pulse arrangement,
padding and transient. The same vocabulary works for every permitted r. -/
theorem arbitrary_accuracy (z m : Nat)
    (large : max (5*(z+6)) (RingWindow.width (5*(z+6)))≤m) :
    ∃ A : Finset (Word m), 2^z*A.card≤2^m ∧
      ∀ r,10*m+11≤r → ∀w : Word m,(∃i,w i=true) →
        EventuallyWord (List.replicate r false ++ List.ofFn w) → w∈A := by
  let cut : 5*(z+6)≤m := (Nat.le_max_left ..).trans large
  refine ⟨allowed cut,?_,fun r wide w hit cand=>
    necessary r m _ cut wide ((Nat.le_max_right ..).trans large) w hit cand⟩
  have est:=fraction m (z+6) cut
  rw [Nat.pow_add] at est
  have scaled : (2^z * (allowed cut).card)*64≤34*2^m := by
    simpa only [show 2^6=64 from rfl,Nat.mul_right_comm (2^z)] using est
  omega

end Rule30Submission.PulseMass
