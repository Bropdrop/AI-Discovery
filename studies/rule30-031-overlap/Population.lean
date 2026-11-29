import PopulationFront
import PopulationSelect

namespace Rule30Submission.Population
open PopulationFront PopulationSelect

/-- The boundary need only supply one black input per sampled block. -/
def Pulses (u : Hist) (P : Nat) := ∀ a, ∃ r<P,u (a*P+r) 0=true

private def Covers (P K H count : Nat) := ∀ u : Hist, Driven u → Pulses u P →
  ∀ a : Nat, ∃ m, a≤m ∧ m≤a+H ∧ Rich (u (m*P)) K count

private theorem one (P : Nat) (pos : 0<P) : Covers P (2*P) 1 1 := by
  intro u dyn pulse a
  obtain ⟨t,when_,x,lo,hi,on⟩:=first_sample u dyn (a*P) P pos (pulse a)
  have rich : Rich (u t) (2*P) 1 := by
    refine ⟨{x},by simp,?_⟩
    intro j mem
    simpa only [Finset.mem_singleton.mp mem] using And.intro lo (And.intro hi on)
  rcases when_ with eq|eq
  · exact ⟨a,by omega,by omega,eq ▸ rich⟩
  · refine ⟨a+1,by omega,by omega,?_⟩
    simpa only [eq,Nat.succ_mul] using rich

/-- In every H+1 consecutive phase samples, more than b black cells must
    occur together in a fixed finite eastern window. K and H are uniform in
    the entire eastern starting row and in every driver satisfying Pulses. -/
theorem uniform (P b : Nat) (pos : 0<P) :
    ∃ K H : Nat, ∀ u : Hist, Driven u → Pulses u P → ∀ a : Nat,
      ∃ m, a≤m ∧ m≤a+H ∧ Rich (u (m*P)) K (b+1) := by
  induction b with
  | zero => exact ⟨2*P,1,one P pos⟩
  | succ b ih =>
    obtain ⟨K,H,ih⟩:=ih
    let ticks:=(K+1+H)*P
    let W:=2*ticks
    let bound:=K+(b+2)*W
    refine ⟨bound,H+(K+1)+H,?_⟩
    intro u dyn pulse a
    obtain ⟨n0,lo0,hi0,early⟩:=ih u dyn pulse a
    rcases split (u (n0*P)) K W (b+2) with done|hole
    · exact ⟨n0,lo0,by omega,done⟩
    obtain ⟨block,empty_⟩:=hole
    obtain ⟨S,card,lit⟩:=early
    obtain ⟨p,mem⟩:=Finset.card_pos.mp (by omega : 0<S.card)
    let start:=K+block.val*W
    have win : ∀ x,start<x → x≤start+W → u (n0*P) x=false := by
      simpa only [start,Nat.succ_mul,Nat.add_assoc] using empty_
    obtain ⟨j,before,black,white⟩:=anchor (u (n0*P)) K start W
      (by dsimp [start]; omega) ⟨p,lit p mem⟩ win
    obtain ⟨n1,lo1,hi1,later⟩:=ih u dyn pulse (n0+K+1)
    let q:=(n1-n0)*P
    have elapsed : n0*P+q=n1*P := by
      change n0*P+(n1-n0)*P=n1*P
      rw [←Nat.add_mul,show n0+(n1-n0)=n1 by omega]
    have tick_bound : q≤ticks := Nat.mul_le_mul_right P (by omega)
    have far : K<j+q := by
      have e:=Nat.le_mul_of_pos_right (n1-n0) pos
      dsimp [q]; omega
    have end_ : start+W≤bound := by
      have e:=Nat.mul_le_mul_right W (show block.val+1≤b+2 by omega)
      rw [Nat.succ_mul] at e
      dsimp [start,bound]; omega
    have reach : j+q≤bound := by dsimp [W] at end_; omega
    have on:=tip u dyn (n0*P) j ticks black white q tick_bound
    rw [elapsed] at on
    exact ⟨n1,by omega,by omega,extend _ _ _ _ _ later far reach on⟩

/-- On every nonzero periodic driver all sampled blocks contain a black input;
    any temporal origin may be used as phase zero. -/
theorem pulses_of_period (u : Hist) (P : Nat)
    (clock : ∀ t,u (t+P) 0=u t 0) (lit : ∃ r<P,u r 0=true) : Pulses u P := by
  obtain ⟨r,lo,hit⟩:=lit
  intro a
  refine ⟨r,lo,?_⟩
  induction a with
  | zero => simpa using hit
  | succ a ih =>
    rw [Nat.succ_mul,show a*P+P+r=a*P+r+P by omega,clock]
    exact ih

/-- Some particular rich eastern word of the guaranteed width recurs
    arbitrarily far out on this very sampled trajectory. -/
theorem recurrent (P b : Nat) (pos : 0<P) (u : Hist) (dyn : Driven u) (pulse : Pulses u P) :
    ∃ K m : Nat, Rich (u (m*P)) K (b+1) ∧ ∀ B, ∃ n≥B,
      ∀ j,0<j → j≤K → u (n*P) j=u (m*P) j := by
  classical
  obtain ⟨K,H,uniform_⟩:=uniform P b pos
  have all:=uniform_ u dyn pulse
  choose pick large _ rich using all
  let word (n : Nat) (j : Fin K) := u (pick n*P) (j.val+1)
  let dead (w : Fin K→Bool) := ∃ N,∀ t≥N,word t≠w
  let stop (w : Fin K→Bool) := if e : dead w then Classical.choose e else 0
  let cutoff:=Finset.univ.sup stop
  have repeats (B : Nat) : ∃n≥B,word n=word cutoff := by
    by_contra! gone
    have dead_ : dead (word cutoff) := ⟨B,gone⟩
    have bound : stop (word cutoff)≤cutoff := Finset.le_sup (Finset.mem_univ _)
    have eq : stop (word cutoff)=Classical.choose dead_ := dite_eq_left dead_
    exact (Classical.choose_spec dead_ cutoff (eq ▸ bound)) rfl
  refine ⟨K,pick cutoff,rich cutoff,?_⟩
  intro B
  obtain ⟨n,ge,rep⟩:=repeats B
  refine ⟨pick n,by have e:=large n; omega,?_⟩
  intro j posj cap
  have e:=congrFun rep (⟨j-1,by omega⟩ : Fin K)
  simpa only [word,show j-1+1=j by omega] using e

end Rule30Submission.Population
