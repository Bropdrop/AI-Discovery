import OverlapMasks

namespace Rule30Submission.OverlapLive
open Rule30Submission SourceMemory OverlapMasks OverlapProfiles

/-- All shifted two-tick readings in one observation are made at precisely x. -/
def read (P : Nat) (ds : List Nat) (t : Nat) (x : Int) : Bool :=
  (ds.map (fun i => Scale.response (AncestralTest.lagged P) 2 (t+i) x)).foldr xor false

private theorem lag_two (P t : Nat) (x : Int) :
    Scale.response (AncestralTest.lagged P) 2 t x=
      xor (Scale.response Q 2 (t+P) x) (Scale.response Q 2 t x) := by
  have e := Region.linear (fun s => Q (s+P)) Q 2 t x
  change Scale.response (AncestralTest.lagged P) 2 t x = _ at e
  rw [e]
  simp only [NestTransfer.block,show t+1+P=t+P+1 by omega]

private theorem site (h t i : Nat) :
    Scale.response Q 2 (t+i) ((h+1:Nat)-(t:Int))=block (h+i) (t+i) := by
  simp only [OverlapProfiles.block,show ((h+i+1:Nat):Int)-(t+i:Nat)=((h+1:Nat):Int)-t by omega]

private theorem tap_append (a b : List Nat) (h t : Nat) :
    taps (a++b) h t=xor (taps a h t) (taps b h t) := by
  induction a with
  | nil => simp [taps]
  | cons k a ih =>
    change xor _ (taps (a++b) h t)=xor (xor _ (taps a h t)) (taps b h t)
    rw [ih,Bool.xor_assoc]

private def lower (P n : Nat) (ds : List Nat) := n :: ((ds.map (fun i=>i+P)) ++ ds)

private theorem split (P : Nat) (ds : List Nat) (h t : Nat) :
    read P ds t ((h+1:Nat)-(t:Int)) =
      xor (taps (ds.map (fun i=>i+P)) h t) (taps ds h t) := by
  induction ds with
  | nil => rfl
  | cons i ds ih =>
    change xor (Scale.response (AncestralTest.lagged P) 2 (t+i) _) (read P ds t _)=
      xor (xor _ (taps (ds.map (fun i=>i+P)) h t)) (xor _ (taps ds h t))
    rw [lag_two,show t+i+P=t+(i+P) by omega,site,site,ih]
    simp [Bool.xor_left_comm,Bool.xor_comm]

private theorem expand (P n : Nat) (ds : List Nat) (h t : Nat) :
    read P (n::ds) t ((h+1:Nat)-(t:Int)) =
      xor (block (h+(n+P)) (t+(n+P))) (taps (lower P n ds) h t) := by
  change xor (Scale.response (AncestralTest.lagged P) 2 (t+n) _) (read P ds t _)=
    xor _ (xor (block (h+n) (t+n)) (taps (_++ds) h t))
  rw [lag_two,show t+n+P=t+(n+P) by omega,site,site,split,tap_append]
  simp only [Bool.xor_assoc]

private theorem below (P n : Nat) (ds : List Nat) (pos : 0<P) (sm : ∀ i∈ds,i<n) :
    ∀ i∈lower P n ds,i<n+P := by
  intro i hi
  simp only [lower,List.mem_cons,List.mem_append,List.mem_map] at hi
  rcases hi with rfl | ⟨j,hj,rfl⟩ | h
  · omega
  · have := sm j hj; omega
  · have := sm i h; omega

/-- Any fixed highest lagged tap survives the independently chosen lower
    overlaps on even and odd starts, cofinally along some arbitrarily deep
    western ray. This is a physical source observation, with one common site
    for all taps at a given start. -/
theorem recurrent (P n H : Nat) (even odd : List Nat) (pos : 0<P)
    (even_lt : ∀ i∈even,i<n) (odd_lt : ∀ i∈odd,i<n) :
    ∃ h≥H,∀ T,∃ t≥T,
      read P (n::(if t%2=0 then even else odd)) t ((h+1:Nat)-(t:Int))=true := by
  obtain ⟨h,deep,alive⟩ := OverlapMasks.recurrent (n+P) H (lower P n even) (lower P n odd)
      (below P n even pos even_lt) (below P n odd pos odd_lt)
  refine ⟨h,deep,?_⟩
  intro T
  obtain ⟨t,late,yes⟩:=alive T
  refine ⟨t,late,?_⟩
  rw [expand]
  by_cases z : t%2=0 <;> simpa [filtered,z] using yes

end Rule30Submission.OverlapLive
