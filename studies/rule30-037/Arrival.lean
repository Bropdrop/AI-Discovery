import R036
import Ruliology.CellularAutomata.Rule30WhitePulse

namespace Rule30Submission.Arrival
open Ruliology.CellularAutomata Rule30Realization Rule30Jen

/-- At the first arrival from a white interval the two faces are read by XOR.
    The exterior may be arbitrary on both sides. -/
theorem hollow_read (x : Int→Bool) (a : Nat) (p : Int) (n : Nat) (pos : 0<n)
    (empty_ : ∀ q : Int, p-(n:Int)<q → q<p+n → evol x a q=false) :
    evol x (a+n) p = xor (evol x a (p-n)) (evol x a (p+n)) := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      change rule (evol x a (p-1)) (evol x a p) (evol x a (p+1)) = _
      rw [empty_ p (by omega) (by omega)]; rfl
    | succ k =>
      let n:=k+1
      have blank_ (q : Int) (lo : p-(n:Int)<q) (hi : q<p+n) : evol x (a+1) q=false := by
        rw [evol,empty_ (q-1) (by dsimp [n] at lo; omega) (by dsimp [n] at hi; omega),
          empty_ q (by dsimp [n] at lo; omega) (by dsimp [n] at hi; omega),
          empty_ (q+1) (by dsimp [n] at lo; omega) (by dsimp [n] at hi; omega)]; rfl
      rw [show a+(k+1+1)=(a+1)+(k+1) by omega,ih (a+1) (by omega) blank_]
      rw [evol,evol,empty_ (p-(↑(k+1):Int)) (by omega) (by omega),
        empty_ (p-(↑(k+1):Int)+1) (by omega) (by omega),
        empty_ (p+(↑(k+1):Int)-1) (by omega) (by omega),
        empty_ (p+(↑(k+1):Int)) (by omega) (by omega)]
      simp [rule,sub_sub,add_assoc]

/-- During a white run, an east vacancy of depth d−1 forces the matching
    west vacancy. At depth d the XOR of the two facing sites is known. -/
theorem paired_faces (x : Int→Bool) (a : Nat) (p : Int) (d : Nat) (pos : 0<d)
    (white : ∀ t<d,evol x (a+t) p=false)
    (east : ∀ j : Nat,0<j → j<d → evol x a (p+j)=false) :
    (∀ j : Nat,0<j → j<d → evol x a (p-j)=false) ∧
    xor (evol x a (p-d)) (evol x a (p+d))=evol x (a+d) p := by
  have middle:=white 0 pos
  simp only [Nat.add_zero] at middle
  have empty_ (k : Nat) (cap : k≤d) : ∀ q:Int,p-(k:Int)<q → q<p+k → evol x a q=false := by
    induction k with
    | zero => omega
    | succ k ih =>
      intro q lo hi
      by_cases single : q=p
      · rwa [single]
      by_cases right : p<q
      · simpa only [show p+(((q-p).toNat:Nat):Int)=q by omega] using east (q-p).toNat (by omega) (by omega)
      by_cases interior : p-(k:Int)<q
      · exact ih (by omega) _ interior (by omega)
      have edge : q=p-k := by omega
      have hit:=hollow_read x a p k (by omega) (ih (by omega))
      rw [white k (by omega),east k (by omega) (by omega)] at hit
      simpa [edge] using hit.symm
  refine ⟨fun j hj cap=>empty_ d le_rfl _ (by omega) (by omega),(hollow_read x a p d pos (empty_ d le_rfl)).symm⟩

/-- With a white driver the first neighbour is exactly the indicator that
    a black bit in the initial right ray has had time to arrive. -/
theorem white_read (x : Int→Bool) (a : Nat) (p : Int) (h : Nat)
    (white : ∀ t<h,evol x (a+t) p=false) :
    evol x (a+h) (p+1)=true ↔ ∃ j : Nat, 1≤j ∧ j≤h+1 ∧ evol x a (p+j)=true := by
  constructor
  · intro lit
    by_contra! no
    have empty_ (t : Nat) (cap : t≤h) : ∀ j : Nat,0<j → t+j≤h+1 → evol x (a+t) (p+j)=false := by
      induction t with
      | zero => intro j pos room; simpa using no j pos (by omega)
      | succ t ih =>
        intro j pos room
        have prev (k : Nat) (small : t+k≤h+1) : evol x (a+t) (p+k)=false := by
          cases k with
          | zero => simpa using white t (by omega)
          | succ k => exact ih (by omega) _ (by omega) small
        rw [show a+(t+1)=a+t+1 by omega,evol,show p+(j:Int)-1=p+((j-1:Nat):Int) by omega,
          show p+(j:Int)+1=p+((j+1:Nat):Int) by omega,prev _ (by omega),prev _ (by omega),prev _ (by omega)]; rfl
    exact Bool.noConfusion (lit.symm.trans (empty_ h le_rfl 1 (by decide) (by omega)))
  · rintro ⟨j,positive,cap,on⟩
    have reach:=Rule30WhitePulse.black_reaches_boundary x (j-1) p a (fun s hs=>white s (by omega))
      (by simpa [Nat.sub_add_cancel positive] using on)
    have stays:=Rule30FiniteBlackRuns.black_stays x p (a+(j-1)) (h-(j-1))
      (fun k bound=>by rw [Nat.add_assoc]; exact white _ (by omega)) reach
    simpa only [show a+(j-1)+(h-(j-1))=a+h by omega] using stays (h-(j-1)) le_rfl

/-- A fork in a white run has a simultaneous physical signature on both
sides at the beginning of the run. The interiors in both rows are white,
and the two boundary bits both change at the same first spatial depth. -/
theorem split_shell (x : Int→Bool) (a b : Nat) (p : Int) (h : Nat)
    (white : ∀ t≤h,evol x (a+t) p=false)
    (clock : ∀ t≤h+1,evol x (a+t) p=evol x (b+t) p)
    (split : evol x (a+h) (p+1)≠evol x (b+h) (p+1)) :
    ∃ d : Nat, 1≤d ∧ d≤h+1 ∧
      (∀ q : Int,p-(d:Int)<q → q<p+d → evol x a q=false ∧ evol x b q=false) ∧
      evol x a (p-d)≠evol x b (p-d) ∧ evol x a (p+d)≠evol x b (p+d) := by
  have wb (t : Nat) (cap : t≤h) : evol x (b+t) p=false := (clock t (by omega)).symm.trans (white t cap)
  have read (v : Nat) (wh : ∀ t≤h,evol x (v+t) p=false) :=
    white_read x v p h (fun t ht=>wh t ht.le)
  let hit (d : Nat) := 1≤d ∧ d≤h+1 ∧ (evol x a (p+d)=true ∨ evol x b (p+d)=true)
  obtain ⟨d0,marks⟩ : ∃ d, hit d := by
    cases ca : evol x (a+h) (p+1) with
    | true =>
      obtain ⟨z,l,r,e⟩:=(read a white).mp ca
      exact ⟨z,l,r,Or.inl e⟩
    | false =>
      have cb : evol x (b+h) (p+1)=true := by cases e : evol x (b+h) (p+1) <;> simp_all
      obtain ⟨z,l,r,e⟩:=(read b wb).mp cb
      exact ⟨z,l,r,Or.inr e⟩
  let d:=Nat.find (show ∃ d,hit d from ⟨d0,marks⟩)
  have spec : hit d:=Nat.find_spec _
  obtain ⟨lo,cap,face⟩:=spec
  have zero (j : Nat) (pos : 0<j) (lt : j<d) : evol x a (p+j)=false ∧ evol x b (p+j)=false := by
    have no:=Nat.find_min (show ∃ d,hit d from ⟨d0,marks⟩) lt
    change ¬(1≤j ∧ j≤h+1 ∧ _) at no
    cases va : evol x a (p+j) <;> cases vb : evol x b (p+j) <;> simp_all <;> omega
  have neRight : evol x a (p+d)≠evol x b (p+d) := by
    intro eq
    have both : evol x a (p+d)=true ∧ evol x b (p+d)=true := by rcases face with v|v <;> simp_all
    exact split (((read a white).mpr ⟨d,lo,cap,both.1⟩).trans ((read b wb).mpr ⟨d,lo,cap,both.2⟩).symm)
  obtain ⟨westA,xa⟩:=paired_faces x a p d lo (fun t ht=>white t (by omega)) (fun j pos lt=>(zero j pos lt).1)
  obtain ⟨westB,xb⟩:=paired_faces x b p d lo (fun t ht=>wb t (by omega)) (fun j pos lt=>(zero j pos lt).2)
  have sides := xa.trans ((clock d cap).trans xb.symm)
  refine ⟨d,lo,cap,?_,?_,neRight⟩
  · intro q l r
    rcases lt_trichotomy q p with less|eq|more
    · have idx : p-(((p-q).toNat:Nat):Int)=q := by omega
      rw [←idx]; exact ⟨westA _ (by omega) (by omega),westB _ (by omega) (by omega)⟩
    · simpa [eq] using And.intro (white 0 (Nat.zero_le _)) (wb 0 (Nat.zero_le _))
    · have idx : p+(((q-p).toNat:Nat):Int)=q := by omega
      simpa only [idx] using zero (q-p).toNat (by omega) (by omega)
  · intro eq
    rw [eq] at sides
    exact neRight (Bool.xor_right_inj.mp sides)

/-- Under any proposed singleton period, these simultaneous, hollow
opposite-side discrepancies occur arbitrarily late one period apart. -/
theorem singleton_shells (T P N : Nat) (positive : 0<P)
    (per : ∀ t, T≤t → cell (t+P) 0=cell t 0) :
    ∃ a d : Nat, N≤a ∧ 1≤d ∧ d≤P ∧ cell (a-1) 0=true ∧
      (∀ q : Int,-(d:Int)<q → q<d → cell a q=false ∧ cell (a+P) q=false) ∧
      cell a (-(d:Int))≠cell (a+P) (-(d:Int)) ∧ cell a (d:Int)≠cell (a+P) (d:Int) := by
  classical
  obtain ⟨start,late,black⟩ : ∃ s, max N T≤s ∧ cell s 0=true := by
    by_contra! no
    exact Rule30Prize.no_column_eventually_constant 0 ⟨max N T,false,fun t ht=>by simpa using no t ht⟩
  have fork:=Rule30MaskedJen.masked_jen_center positive per (start+1)
  push Not at fork
  obtain ⟨z,hz,wz,split⟩:=fork
  let blacks := (Finset.range z).filter (fun t=>start≤t ∧ cell t 0=true)
  have belongs : start ∈ blacks := by simp [blacks,show start<z by omega,black]
  let lastB := blacks.max' ⟨start,belongs⟩
  have lastMem : lastB∈blacks := Finset.max'_mem _ _
  have lastVal : lastB<z ∧ start≤lastB ∧ cell lastB 0=true := by simpa [blacks] using lastMem
  let a:=lastB+1
  let h:=z-a
  have recover : a+h=z := by dsimp [a,h];omega
  have white (t : Nat) (ht : t≤h) : cell (a+t) 0=false := by
    cases val : cell (a+t) 0 with
    | false => rfl
    | true =>
      by_cases final_ : a+t=z
      · rw [final_,wz] at val; contradiction
      have mem : a+t∈blacks := by simp [blacks,show a+t<z by omega,show start≤a+t by dsimp [a];omega,val]
      have bound:=Finset.le_max' _ _ mem
      change a+t≤lastB at bound
      dsimp [a] at bound; omega
  have room : h+1≤P := by
    by_contra! no
    have old:=per lastB (by omega)
    have new:=white (P-1) (by omega)
    rw [show a+(P-1)=lastB+P by dsimp [a]; omega,old,lastVal.2.2] at new
    contradiction
  have ss:=split_shell seed a (a+P) 0 h
    (by simpa only [evol_seed] using white)
    (fun t _=>by simp only [evol_seed,show a+P+t=(a+t)+P by omega]; exact (per _ (by dsimp [a];omega)).symm)
    (by simpa only [evol_seed,Int.zero_add,recover,show a+P+h=z+P by omega,ne_comm] using split)
  obtain ⟨d,dl,dh,hole,hw,he⟩:=ss
  refine ⟨a,d,by dsimp [a];omega,dl,by omega,by simpa [a] using lastVal.2.2,?_⟩
  simpa only [evol_seed,Int.zero_sub,Int.zero_add] using And.intro hole (And.intro hw he)

/-- The actual singleton can realize a hollow split with the same following
center word. The two short center observations do not decide the edge from
which the first black arrived. -/
theorem short_control :
    ([-2,-1,0,1,2] : List Int).map (cell 6) = [true,false,false,false,false] ∧
    ([-2,-1,0,1,2] : List Int).map (cell 17) = [false,false,false,false,true] ∧
    ([5,6,7,8] : List Nat).map (fun t=>cell t 0)=[true,false,false,true] ∧
    ([16,17,18,19] : List Nat).map (fun t=>cell t 0)=[true,false,false,true] := by
  have read (t : Nat) (x : Int) (lo : -(t:Int)≤x) :
      cell t x=(Rule30Window.row t t).testBit (x+t).toNat := by
    rw [Rule30Window.row_testBit t t le_rfl,Int.toNat_of_nonneg (by omega),add_sub_cancel_right]
  simp only [List.map_cons,List.map_nil]
  simp (disch := decide) only [read]
  decide +kernel

end Rule30Submission.Arrival
