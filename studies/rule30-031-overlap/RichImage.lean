import Population
import ReservoirPhase
import Ruliology.CellularAutomata.Rule30Prize

namespace Rule30Submission.RichImage
open Ruliology.CellularAutomata Rule30Jen
open Rule30Submission ReservoirCount ReservoirPhase

private theorem same_phase (N P : Nat) (per : ∀ t≥N,cell (t+P) 0=cell t 0) (a s : Nat) :
    cell (N+a*P+s) 0=cell (N+s) 0 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul,show N+(a*P+P)+s=N+a*P+s+P by omega,per _ (by omega)]
    exact ih

private theorem future (N P W k a b r : Nat) (per : ∀ t≥N,cell (t+P) 0=cell t 0)
    (eq : «prefix» (rows N P) W a=«prefix» (rows N P) W b) (room : k+r*P≤W) :
    «prefix» (rows N P) k (a+r)=«prefix» (rows N P) k (b+r) := by
  funext i
  have h:=ReservoirBranch.triangle (N+a*P) (N+b*P) W
    (fun s=>(same_phase N P per a s).trans (same_phase N P per b s).symm) eq
    (r*P) (i.val+1) (by omega)
  simpa only [«prefix»,rows,Nat.add_mul,Nat.add_assoc] using h

private theorem stable (N P W : Nat) :
    ∃ A,∀ s≥A,«prefix» (rows N P) W s ∈ reservoir (rows N P) W := by
  classical
  let f := «prefix» (rows N P) W
  let stop (w : Word W) := if h : ∃L,∀n≥L,f n≠w then h.choose else 0
  refine ⟨Finset.univ.sup stop,?_⟩
  intro s late_
  simp only [reservoir,Finset.mem_filter,Finset.mem_univ,true_and]
  intro B
  by_contra! gone
  have dead : ∃L,∀n≥L,f n≠f s := ⟨B,gone⟩
  have le : stop (f s)≤s := (Finset.le_sup (f:=stop) (Finset.mem_univ _)).trans late_
  have e : stop (f s)=dead.choose := dite_eq_left dead
  exact dead.choose_spec s (e ▸ le) rfl

/-- Backward finite-set covering. Every recurrent small word is determined
    by a recurrent marked large word at one of H+1 preceding delays. -/
theorem cover (N P k W H : Nat) (per : ∀ t≥N,cell (t+P) 0=cell t 0)
    (mark : Word W→Prop) [DecidablePred mark] (room : k+H*P≤W)
    (syndetic : ∀ a,∃s,a≤s ∧ s≤a+H ∧ mark («prefix» (rows N P) W s)) :
    (reservoir (rows N P) k).card≤(H+1)*((reservoir (rows N P) W).filter mark).card := by
  classical
  let small:=reservoir (rows N P) k
  let big:=(reservoir (rows N P) W).filter mark
  obtain ⟨A,always⟩:=stable N P W
  have reps (x : ↥small) : ∃s r : Nat, r≤H ∧
      «prefix» (rows N P) k (s+r)=x.val ∧ «prefix» (rows N P) W s∈big := by
    have often : recurs (rows N P) k x.val := (Finset.mem_filter.mp x.property).2
    obtain ⟨m,large,hit⟩:=often (A+H)
    obtain ⟨s,after_,before_,good⟩:=syndetic (m-H)
    refine ⟨s,m-s,by omega,?_,Finset.mem_filter.mpr ⟨always s (by omega),good⟩⟩
    rwa [show s+(m-s)=m by omega]
  choose s r cap reading marked using reps
  let encode (x : ↥small) : Fin (H+1) × ↥big :=
    (⟨r x,by have h:=cap x; omega⟩,⟨_,marked x⟩)
  have inj : Function.Injective encode := by
    intro x y eql
    have d : r x=r y := congrArg (fun p : Fin (H+1) × ↥big=>p.1.val) eql
    have w : «prefix» (rows N P) W (s x)=«prefix» (rows N P) W (s y) :=
      congrArg (fun p : Fin (H+1) × ↥big=>p.2.val) eql
    have delay := Nat.mul_le_mul_right P (cap x)
    have f:=future N P W k (s x) (s y) (r x) per w (by omega)
    apply Subtype.ext
    exact (reading x).symm.trans (f.trans (by rw [d]; exact reading y))
  simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] using
    Fintype.card_le_of_injective encode inj

private def padded {W : Nat} (w : Word W) (j : Nat) : Bool :=
  if h : 0<j ∧ j≤W then w ⟨j-1,by omega⟩ else false

/-- The first K positive sites of a width-W word contain at least b+1 black
    cells. Sites outside the word are counted as white. -/
def popMark (W K b : Nat) (w : Word W) : Prop := PopulationSelect.Rich (padded w) K (b+1)

/-- Marking depends only on the first K coordinates. -/
theorem popMark_truncate {K W b : Nat} (le : K≤W) (w : Word W) :
    popMark W K b w ↔ popMark K K b (shorten le w) := by
  have agree (j : Nat) (lo : 0<j) (hi : j≤K) : padded (shorten le w) j=padded w j := by
    simp only [padded,dite_eq_left (And.intro lo hi),dite_eq_left (And.intro lo (hi.trans le)),shorten]
  constructor
  · rintro ⟨S,card,sites⟩
    refine ⟨S,card,fun j h=>?_⟩
    obtain ⟨lo,hi,black⟩:=sites j h
    exact ⟨lo,hi,(agree j lo hi).trans black⟩
  · rintro ⟨S,card,sites⟩
    refine ⟨S,card,fun j h=>?_⟩
    obtain ⟨lo,hi,black⟩:=sites j h
    exact ⟨lo,hi,(agree j lo hi).symm.trans black⟩

/-- Recurrent eastern words of width W carrying b+1 black sites already
    in their first K positive sites. -/
noncomputable def rich (N P W K b : Nat) : Finset (Word W) := by
  classical
  exact (reservoir (rows N P) W).filter (popMark W K b)

private def actual (N t j : Nat) := cell (N+t) (j:Int)

private theorem driven_pulses (N P : Nat) (positive : 0<P) (per : ∀ t≥N,cell (t+P) 0=cell t 0) :
    PopulationFront.Driven (actual N) ∧ Population.Pulses (actual N) P := by
  let u:=actual N
  have dyn : PopulationFront.Driven u := by
    intro t j
    change cell (N+(t+1)) ((j+1:Nat):Int)=_
    rw [show N+(t+1)=N+t+1 by omega,cell,
      show ((j+1:Nat):Int)-1=j by omega,show ((j+1:Nat):Int)+1=((j+2:Nat):Int) by omega]
    rfl
  have on : ∃r<P,u r 0=true := by
    by_contra! off
    apply Rule30Prize.no_column_eventually_constant 0
    refine ⟨N,false,?_⟩
    intro t late_
    let a:=(t-N)/P
    let r:=(t-N)%P
    have sum : t=N+a*P+r := by
      have e:=Nat.mod_add_div (t-N) P
      rw [Nat.mul_comm P] at e
      dsimp [a,r]; omega
    have er:=same_phase N P per a r
    rw [←sum] at er
    have dark:=off r (Nat.mod_lt _ positive)
    change cell (N+r) 0≠true at dark
    cases hl : cell (N+r) 0 with
    | false => exact er.trans hl
    | true => exact False.elim (dark hl)
  have pulse:=Population.pulses_of_period u P (fun t=>by
    change cell (N+(t+P)) 0=cell (N+t) 0
    rw [←Nat.add_assoc,per _ (by omega)]) on
  exact ⟨dyn,pulse⟩

private theorem mark_of_row (N P W K b s : Nat) (wide : K≤W)
    (row : PopulationSelect.Rich (actual N (s*P)) K (b+1)) :
    popMark W K b («prefix» (rows N P) W s) := by
  obtain ⟨S,num,sites⟩:=row
  refine ⟨S,num,?_⟩
  intro j mem
  obtain ⟨pos,cap,black⟩:=sites j mem
  refine ⟨pos,cap,?_⟩
  simp only [padded,dite_eq_left (show 0<j ∧ j≤W from ⟨pos,cap.trans wide⟩),
    «prefix»,rows,show j-1+1=j by omega]
  exact black

/-- One fixed population window and waiting bound work on this phase at
    every larger width. All returned marks concern the same positive sites. -/
theorem marked_often (N P b : Nat) (positive : 0<P) (per : ∀ t≥N,cell (t+P) 0=cell t 0) :
    ∃ K H : Nat, ∀ W, K≤W → ∀ a, ∃s,a≤s ∧ s≤a+H ∧
      popMark W K b («prefix» (rows N P) W s) := by
  obtain ⟨dyn,pulse⟩:=driven_pulses N P positive per
  obtain ⟨K,H,uniform_⟩:=Population.uniform P b positive
  refine ⟨K,H,?_⟩
  intro W wide a
  obtain ⟨s,early,late_,black⟩:=uniform_ _ dyn pulse a
  exact ⟨s,early,late_,mark_of_row N P W K b s wide black⟩

/-- At either this phase sample or the next, the first 2P positive sites
    contain a black cell. There are no unspecified width or waiting constants. -/
theorem one_often (N P : Nat) (positive : 0<P) (per : ∀ t≥N,cell (t+P) 0=cell t 0)
    (W : Nat) (wide : 2*P≤W) (a : Nat) :
    ∃s,a≤s ∧ s≤a+1 ∧ popMark W (2*P) 0 («prefix» (rows N P) W s) := by
  obtain ⟨dyn,pulse⟩:=driven_pulses N P positive per
  obtain ⟨t,side,j,lo,hi,on⟩:=PopulationFront.first_sample _ dyn (a*P) P positive (pulse a)
  have mark (s : Nat) (when_ : t=s*P) : popMark W (2*P) 0 («prefix» (rows N P) W s) := by
    apply mark_of_row N P W (2*P) 0 s wide
    refine ⟨{j},by simp,?_⟩
    intro x mem
    rw [Finset.mem_singleton.mp mem]
    exact ⟨lo,hi,when_ ▸ on⟩
  rcases side with eq|eq
  · exact ⟨a,by omega,by omega,mark a eq⟩
  · exact ⟨a+1,by omega,by omega,mark (a+1) (by simpa only [Nat.succ_mul] using eq)⟩

/-- Under a proposed singleton period the number of rich recurrent words
    grows at least linearly with the width, on one fixed sampled phase. -/
theorem linear (N P b : Nat) (positive : 0<P) (per : ∀ t≥N,cell (t+P) 0=cell t 0) :
    ∃ K H : Nat, ∀ n, H≤n → K≤1+n*P →
      n-H+1≤(H+1)*(rich N P (1+n*P) K b).card := by
  classical
  obtain ⟨K,H,syndetic⟩:=marked_often N P b positive per
  refine ⟨K,H,?_⟩
  intro n nH nK
  let W:=1+n*P
  let k:=1+(n-H)*P
  have room : k+H*P≤W := by
    have e := congrArg (fun j : Nat=>j*P) (show n-H+H=n by omega)
    change (n-H+H)*P=n*P at e
    rw [Nat.add_mul] at e
    dsimp [k,W]; omega
  exact (recurrent_count N P positive per (n-H)).trans
    (cover N P k W H per (popMark W K b) room (syndetic W nK))

end Rule30Submission.RichImage
