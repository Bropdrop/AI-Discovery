import OverlapProfiles

namespace Rule30Submission.OverlapMasks
open Ruliology.CellularAutomata Rule30Jen Rule30Diagonals Rule30LeftReset
open Rule30Submission OverlapProfiles

/-- The time and depth change together so every tap is evaluated at the
    same physical site h+1-t. -/
def taps (ds : List Nat) (h t : Nat) :=
  (ds.map (fun i => block (h+i) (t+i))).foldr xor false

def filtered (n : Nat) (even odd : List Nat) (h t : Nat) :=
  xor (block (h+n) (t+n)) (taps (if t%2=0 then even else odd) h t)

private theorem tap_period (ds : List Nat) (L h : Nat)
    (period : ∀ i∈ds,EvPer (block (h+i)) L) : EvPer (taps ds h) L := by
  induction ds with
  | nil => exact ⟨0,fun _ _=>rfl⟩
  | cons a ds ih =>
    obtain ⟨T,rep⟩:=period a List.mem_cons_self
    obtain ⟨S,tail⟩:=ih (fun i m=>period i (List.mem_cons_of_mem a m))
    refine ⟨max T S,fun t late=>?_⟩
    change xor (block (h+a) (t+L+a)) (taps ds h (t+L))=xor (block (h+a) (t+a)) (taps ds h t)
    rw [show t+L+a=t+a+L by omega,rep (t+a) (by omega),tail t (by omega)]

private theorem phases (L h : Nat) (ev : 2∣L) (even odd : List Nat)
    (one : EvPer (taps even h) L) (two : EvPer (taps odd h) L) :
    EvPer (fun t=>taps (if t%2=0 then even else odd) h t) L := by
  obtain ⟨T,a⟩:=one
  obtain ⟨S,b⟩:=two
  obtain ⟨k,rfl⟩:=ev
  refine ⟨max T S,fun t late=>?_⟩
  change taps (if (t+2*k)%2=0 then even else odd) h (t+2*k)=taps (if t%2=0 then even else odd) h t
  rw [show (t+2*k)%2=t%2 by omega]
  by_cases e:t%2=0
  · simp only [ite_eq_left e]; exact a t (by omega)
  · simp only [ite_eq_right e]; exact b t (by omega)

/-- The highest tap is present in both phases. The remaining overlaps may
    be chosen independently on even and odd starts. Such a filter cannot
    erase the actual live correction on all sufficiently deep moving lines. -/
theorem recurrent (n H : Nat) (even odd : List Nat)
    (se : ∀ i∈even,i<n) (so : ∀ i∈odd,i<n) :
    ∃ h≥H,∀ T,∃ t≥T,filtered n even odd h t=true := by
  by_contra! missing
  let K:=H+n+3
  let L:=2^K
  have div : 2∣L := by
    change 2∣2^(H+n+2+1)
    rw [pow_succ]; exact dvd_mul_left _ _
  apply no_common L (Nat.two_pow_pos _)
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases low : j<H+n
    · exact dyadic j K (by dsimp [K]; omega)
    let h:=j-n
    have align : h+n=j := by dsimp [h]; omega
    obtain ⟨A,absent⟩:=missing h (by dsimp [h]; omega)
    have e:=tap_period even L h (fun i mem=>ih (h+i) (by have:=se i mem; omega))
    have o:=tap_period odd L h (fun i mem=>ih (h+i) (by have:=so i mem; omega))
    obtain ⟨B,rep⟩:=phases L h div even odd e o
    have same (t : Nat) (late : A≤t) :
        block j (t+n)=taps (if t%2=0 then even else odd) h t := by
      have z:=absent t late
      simp only [filtered,align] at z
      exact (by decide : ∀ a b:Bool,xor a b≠true → a=b) _ _ z
    refine ⟨A+B+n,fun t late=>?_⟩
    let s:=t-n
    have shift : s+n=t := by dsimp [s]; omega
    have room : A+B≤s := by dsimp [s]; omega
    have as_ := (Nat.le_add_right A B).trans room
    have bs := (Nat.le_add_left B A).trans room
    have first:=same (s+L) (as_.trans (Nat.le_add_right s L))
    have last:=same s as_
    have clock:=rep s bs
    simpa only [show s+L+n=t+L by omega,shift] using first.trans (clock.trans last.symm)

end Rule30Submission.OverlapMasks
