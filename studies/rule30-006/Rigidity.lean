import Rule30Submission
import Ruliology.CellularAutomata.Rule30FiniteMaskedJen
import Ruliology.CellularAutomata.Rule30LeftAntiPeriod

import Ruliology.CellularAutomata.Rule30TraceAmbiguity
namespace Rule30Submission.SingletonRigidity
open Ruliology.CellularAutomata Rule30Realization Rule30Jen Rule30Prize
open Rule30Submission.AncestralRigidity Rule30Submission.Refinement

/-- Closure under forward shifts and cofinal finite-prefix convergence. -/
structure Stable (I : Stream → Prop) : Prop where
  shift : ∀ b, I b → ∀ a, I (tail b a)
  closed : ∀ (b : Stream) (seq : Nat → Stream), (∀ n, I (seq n)) →
    (∀ n, Bridge.Often (fun i => Fits (seq i) b n)) → I b

def OrbitLanguage (x b : Stream) := ∀ n, ∃ i, Fits (tail x i) b n

theorem orbit_language_stable (x : Stream) : Stable (OrbitLanguage x) := by
  constructor
  · intro b mem a n
    obtain ⟨i,fit⟩ := mem (a+n)
    exact ⟨i+a,fun j hj => by simpa [tail,Nat.add_assoc] using fit (a+j) (by omega)⟩
  · intro b seq mem conv n
    obtain ⟨i,_,ok⟩ := conv n 0
    obtain ⟨a,hit⟩ := mem i n
    exact ⟨a,fun j hj => (hit j hj).trans (ok j hj)⟩

theorem preserves_invariant (I : Stream → Prop) (stable : Stable I) (k : Nat) :
    (∃ b, I b ∧ b 0=true ∧ AllCheap b k) →
    ∃ z p, I z ∧ z 0=true ∧ Pure z p ∧ AllCheap z k := by
  induction k with
  | zero =>
    rintro ⟨b,_,h,cheap⟩
    obtain ⟨s,size,eq⟩ := cheap 0
    have nil : s=[] := List.length_eq_zero_iff.mp (by omega)
    subst s
    exact (Bool.noConfusion ((congrFun eq 0).trans h))
  | succ k ih =>
    rintro ⟨b,mem,black,cheap⟩
    by_cases ep : EventuallyPeriodic b
    · obtain ⟨T,P,hp,per⟩ := ep
      obtain ⟨u,hu,one⟩ := Bridge.centerBlack black cheap T
      exact ⟨tail b u,P,stable.shift b mem u,by simpa [tail] using one,
        ⟨hp,fun j => by simpa [tail,Nat.add_assoc] using per (u+j) (by omega)⟩,
        space_shift_closed cheap u⟩
    · obtain ⟨z,c⟩ := Bridge.compact (fun i => tail b i) (Bridge.centerBlack black cheap)
      have conv : ∀ n, Bridge.Often (fun i => Fits (tail b i) z n) := by
        intro n A
        obtain ⟨i,late,_,ok⟩ := c n A
        exact ⟨i,late,ok⟩
      obtain ⟨i,_,one,fit⟩ := c 1 0
      have zb : z 0=true := (fit 0 (by decide)).symm.trans (by simpa [tail] using one)
      obtain ⟨w,p,iw,wb,wp,cost⟩ := ih ⟨z,stable.closed z _ (stable.shift b mem) conv,zb,
        Bridge.centerLimit cheap ep conv⟩
      exact ⟨w,p,iw,wb,wp,fun j => by obtain ⟨s,sz,e⟩ := cost j; exact ⟨s,by omega,e⟩⟩

/-- The returned word occurs to every finite depth in the singleton language. -/
theorem singleton_language_descent (k : Nat) (cheap : AllCheap center k) :
    ∃ z p, OrbitLanguage center z ∧ z 0=true ∧ Pure z p ∧ AllCheap z k :=
  preserves_invariant _ (orbit_language_stable _) k
    ⟨center,fun _ => ⟨0,fun j _ => by simp [tail]⟩,rfl,cheap⟩

/-- Interleave center and the OR of center and its right neighbor. Even shifts
of this binary encoding are ordinary shifts of the two temporal observations. -/
def readPair (x : Int → Bool) (n : Nat) : Bool :=
  if n%2=0 then evol x (n/2) 0 else Rule30FiniteMaskedJen.orCol x 0 (n/2)

private theorem read_local {x y : Int → Bool} (j : Nat)
    (agree : ∀ i, -(j:Int)-1≤i → i≤(j:Int)+1 → x i=y i) : readPair x j=readPair y j := by
  have c (a : Int) (lo : 0 ≤ a) (hi : a≤1) : evol x (j/2) a=evol y (j/2) a :=
    cone _ _ (fun i l h => agree _ (by omega) (by omega))
  simp [readPair,Rule30FiniteMaskedJen.orCol,c 0 (by decide) (by decide),c 1 (by decide) (by decide)]

private def Approx (s : List Int) (k : Nat) (b : Stream) (distinct : Bool) :=
  ∀ N, ∃ u : List Int, s⊆u ∧ u.length≤k ∧
    (distinct=true → readPair (line u)≠b) ∧ Fits (readPair (line u)) b N

/-- Limit points of genuinely different k-cell traces cost one cell less.
The same induction gives closedness when distinctness is not required. -/
private theorem prune (s : List Int) (nd : s.Nodup) (d : Nat) (b : Stream) (v : Bool)
    (approx : Approx s (s.length+d) b v) :
    ∃ u : List Int, u.length+(if v then 1 else 0)≤s.length+d ∧ readPair (line u)=b := by
  classical
  induction d generalizing s with
  | zero =>
    have only (u : List Int) (sub : s⊆u) (le : u.length≤s.length+0) :
        readPair (line u)=readPair (line s) := congrArg readPair (saturates nd le sub)
    have eq : readPair (line s)=b := by
      funext j
      obtain ⟨u,sub,le,_,fits⟩ := approx (j+1)
      exact (congrFun (only u sub le) j).symm.trans (fits j (by omega))
    cases v with
    | false => exact ⟨s,Nat.le_refl _,eq⟩
    | true =>
      obtain ⟨u,sub,le,away,_⟩ := approx 0
      exact (away rfl ((only u sub le).trans eq)).elim
  | succ d ih =>
    by_cases eq : readPair (line s)=b
    · exact ⟨s,by cases v <;> simp <;> omega,eq⟩
    have miss : ∃ j, readPair (line s) j≠b j := by
      apply Classical.byContradiction; intro no; apply eq; funext j
      exact Classical.byContradiction (fun ne => no ⟨j,ne⟩)
    obtain ⟨j,wrong⟩ := miss
    let good := fun (i : Int) (N : Nat) => i∉s ∧ ∃ u : List Int, i∈u ∧ s⊆u ∧
      u.length≤s.length+(d+1) ∧ (v=true → readPair (line u)≠b) ∧ Fits (readPair (line u)) b N
    have freq : Bridge.Often (fun N => ∃ i ∈ sites (j+1), good i N) := by
      intro N
      let M := max N (j+1)
      obtain ⟨u,sub,le,apart,close⟩ := approx M
      have newSite : ∃ i∈sites (j+1), i∉s ∧ i∈u := by
        apply Classical.byContradiction; intro none
        apply wrong
        have localEq : readPair (line s) j = readPair (line u) j := by
          apply read_local
          intro i lo hi
          have mem := (sites_mem (j+1) i).mpr (by omega)
          by_cases inside : i∈s
          · simp [line,inside,sub inside]
          · have outside : i∉u := fun hit => none ⟨i,mem,inside,hit⟩
            simp [line,inside,outside]
        exact localEq.trans (close j (by dsimp [M]; omega))
      obtain ⟨i,mem,out,hit⟩ := newSite
      exact ⟨M,by dsimp [M]; omega,i,mem,out,u,hit,sub,le,apart,close⟩
    obtain ⟨i,_,often⟩ := Bridge.finiteChoice _ _ freq
    have fresh := (often 0).choose_spec.2.1
    have next : Approx (i::s) ((i::s).length+d) b v := by
      intro N
      obtain ⟨M,late,_,u,hit,sub,le,apart,close⟩ := often N
      exact ⟨u,List.cons_subset.mpr ⟨hit,sub⟩,by simp; omega,apart,
        fun q hq => close q (by omega)⟩
    obtain ⟨u,sz,done⟩ := ih (i::s) (List.nodup_cons.mpr ⟨fresh,nd⟩) next
    exact ⟨u,by simp at sz; omega,done⟩

private theorem limit_budget (k : Nat) (b : Stream) (v : Bool)
    (h : ∀ N, ∃ u : List Int, u.length≤k ∧ (v=true → readPair (line u)≠b) ∧
      Fits (readPair (line u)) b N) :
    ∃ u : List Int, u.length+(if v then 1 else 0)≤k ∧ readPair (line u)=b := by
  suffices z : Approx [] (([] : List Int).length+k) b v by simpa using prune [] List.nodup_nil k b v z
  intro N
  obtain ⟨u,sz,aw,ok⟩ := h N
  exact ⟨u,by simp,by simpa using sz,aw,ok⟩


def PairCheap (b : Stream) (k : Nat) := ∀ j, ∃ s : List Int,
  s.length≤k ∧ readPair (line s)=tail b (2*j)

private theorem pair_never_ep {s : List Int} (black : readPair (line s) 0=true) :
    ¬EventuallyPeriodic (readPair (line s)) := by
  rintro ⟨T,P,hp,period⟩
  have nz : ∃ i, line s i=true := ⟨0,black⟩
  obtain ⟨lo,edge,white⟩ := Rule30FiniteConfigs.exists_leftmost (Bridge.lineFin s) nz
  have rep (n : Nat) (hn : T≤n) := periodic_mul period 2 n hn
  apply Rule30FiniteMaskedJen.orCol_not_eventuallyPeriodic edge white 0
  · refine ⟨T,P,hp,fun t ht => ?_⟩
    have e := rep (2*t) (by omega)
    rw [show 2*t+2*P=2*(t+P) by omega] at e
    simpa [readPair] using e
  · refine ⟨T,P,hp,fun t ht => ?_⟩
    have e := rep (2*t+1) (by omega)
    rw [show 2*t+1+2*P=2*(t+P)+1 by omega] at e
    simpa [readPair,show (2*(t+P)+1)/2=t+P by omega,show (2*t+1)/2=t by omega] using e

private theorem even_black {b : Stream} {k : Nat} (cheap : PairCheap b k) (hb : b 0=true) :
    Bridge.Often (fun i => b (2*i)=true) := by
  obtain ⟨s,_,eq⟩ := cheap 0
  have same : readPair (line s)=b := eq.trans (funext (fun j => by simp [tail]))
  have nz : ∃ i, line s i=true := ⟨0,(congrFun same 0).trans hb⟩
  intro N
  apply Classical.byContradiction; intro none
  apply Rule30FiniteConfigs.no_column_eventually_constant_finite (Bridge.lineFin s) nz 0
  refine ⟨N,false,fun t ht => ?_⟩
  have e : evol (line s) t 0=b (2*t) := by simpa [readPair] using congrFun same (2*t)
  rw [e]
  cases v : b (2*t) with
  | false => rfl
  | true => exact (none ⟨t,ht,v⟩).elim

private theorem no_infinite_pair (k : Nat) : ¬∃ b, b 0=true ∧ PairCheap b k := by
  induction k with
  | zero =>
    rintro ⟨b,one,cheap⟩
    obtain ⟨s,sz,eq⟩ := cheap 0
    have nil : s=[] := List.length_eq_zero_iff.mp (by omega)
    subst s
    exact Bool.noConfusion ((congrFun eq 0).trans one)
  | succ k ih =>
    rintro ⟨b,one,cheap⟩
    obtain ⟨s,_,eq⟩ := cheap 0
    have same : readPair (line s)=b := eq.trans (funext (fun j => by simp [tail]))
    have aperiodic : ¬EventuallyPeriodic b := same ▸ pair_never_ep ((congrFun same 0).trans one)
    obtain ⟨z,conv⟩ := Bridge.compact (fun i => tail b (2*i)) (even_black cheap one)
    obtain ⟨i,_,on,hit⟩ := conv 1 0
    apply ih
    refine ⟨z,(hit 0 (by decide)).symm.trans (by simpa [tail] using on),fun j => ?_⟩
    obtain ⟨u,sz,e⟩ := limit_budget (k+1) (tail z (2*j)) true (by
      intro N
      obtain ⟨v,_,_,a⟩ := conv (2*j+N) 0
      obtain ⟨w,later,_,d⟩ := conv (2*j+N) (v+1)
      have make (x : Nat) (fits : Fits (tail b (2*x)) z (2*j+N))
          (ne : tail b (2*(x+j)) ≠ tail z (2*j)) :
          ∃ u : List Int, u.length≤k+1 ∧ (true=true → readPair (line u) ≠ tail z (2*j)) ∧
            Fits (readPair (line u)) (tail z (2*j)) N := by
        obtain ⟨u,sz,eq⟩ := cheap (x+j)
        exact ⟨u,sz,fun _ h => ne (eq.symm.trans h),fun t ht => (congrFun eq t).trans
          (by simpa [tail,Nat.mul_add,Nat.add_assoc] using fits (2*j+t) (by omega))⟩
      by_cases first : tail b (2*(v+j))=tail z (2*j)
      · apply make w d
        intro e
        exact aperiodic (Bridge.repeatEP (by omega) (first.trans e.symm))
      · exact make v a first)
    exact ⟨u,by simp at sz; omega,e⟩

/-- Every budget has a finite obstruction using the actual masked neighboring
signal. From any black reading, some near-future window has no cheap seed. -/
theorem universal_pair_memory (k : Nat) : ∃ N, 0<N ∧ ∀ b : Stream, b 0=true →
    ∃ a ≤ N, ∀ s : List Int, s.length≤k → ¬ Fits (readPair (line s)) (tail b (2*a)) (2*N) := by
  classical
  apply Classical.byContradiction; intro no
  have witnesses (n : Nat) : ∃ b : Stream, b 0=true ∧ ∀ a≤n+1, ∃ s : List Int,
      s.length≤k ∧ Fits (readPair (line s)) (tail b (2*a)) (2*(n+1)) := by
    apply Classical.byContradiction; intro bad
    apply no
    refine ⟨n+1,by omega,fun b black => ?_⟩
    apply Classical.byContradiction; intro fail
    apply bad
    exact ⟨b,black,fun a ha => Classical.byContradiction (fun missing =>
      fail ⟨a,ha,fun s sz ok => missing ⟨s,sz,ok⟩⟩)⟩
  let seq := fun n => (witnesses n).choose
  have prop (n : Nat) := (witnesses n).choose_spec
  obtain ⟨z,conv⟩ := Bridge.compact (A:=fun _ => True) seq (fun n => ⟨n,by omega,trivial⟩)
  obtain ⟨i,_,_,fit⟩ := conv 1 0
  apply no_infinite_pair k
  refine ⟨z,(fit 0 (by decide)).symm.trans (prop i).1,fun j => ?_⟩
  obtain ⟨s,sz,e⟩ := limit_budget k (tail z (2*j)) false (by
    intro n
    obtain ⟨h,late,_,f⟩ := conv (2*j+n) (j+n)
    obtain ⟨s,sz,ok⟩ := (prop h).2 j (by omega)
    exact ⟨s,sz,fun absurd => by contradiction,fun u hu =>
      (ok u (by omega)).trans (f (2*j+u) (by omega))⟩)
  exact ⟨s,by simpa using sz,e⟩


open Rule30Diagonals Rule30LeftAntiPeriod

/-- A phase channel is sampled once every P physical ticks. Its i-th
observable flips after 2^i samples, after a finite onset. -/
def Clock (F : Nat → Stream) (P : Nat) := ∀ i, EvAntiPer (F i) (2^i*P)

private theorem odd_dyadic (n : Nat) (hn : 0<n) : ∃ v q, n=(2*q+1)*2^v := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : n%2=0
    · obtain ⟨v,q,h⟩ := ih (n/2) (by omega) (by omega)
      exact ⟨v+1,q,by rw [Nat.pow_succ,← Nat.mul_assoc,← h]; omega⟩
    · exact ⟨0,n/2,by simp; omega⟩

theorem two_edge_clocks (P : Nat) (hp : 0<P) :
    ∃ l r : Nat → Nat, Clock (fun i => D (l i)) P ∧ Clock (fun i => R (r i)) P := by
  classical
  have left (i : Nat) : ∃ j, EvAntiPer (D j) (2^i*P) := by
    obtain ⟨j,_,anti,_⟩ := D_antiperiodic_unbounded _ (Nat.mul_pos (Nat.two_pow_pos _) hp)
    exact ⟨j,anti⟩
  have right (i : Nat) : ∃ j, EvAntiPer (R j) (2^i*P) := by
    obtain ⟨v,q,e⟩ := odd_dyadic (2^i*P) (Nat.mul_pos (Nat.two_pow_pos _) hp)
    obtain ⟨j,_,_,anti,_,_⟩ := R_infinitely_many_halfDensity v
    exact ⟨j,e ▸ EvAntiPer.odd_mul (f:=R j) ⟨0,fun t _ => anti t⟩ q⟩
  exact ⟨fun i => (left i).choose,fun i => (right i).choose,
    fun i => (left i).choose_spec,fun i => (right i).choose_spec⟩

/-- Across 2^n consecutive stride-P samples all n-bit label words occur.
A second period of the window is an exact return. -/
theorem clock_block {F : Nat → Stream} {P : Nat} (clock : Clock F P) (n : Nat) :
    ∃ A, (∀ t ≥ A, ∀ i < n, F i (t+2^n*P)=F i t) ∧
      ∀ t ≥ A, ∀ bits : Stream, ∃ u < 2^n, ∀ i < n, F i (t+u*P)=bits i := by
  induction n with
  | zero => exact ⟨0,fun _ _ i hi => by omega,fun _ _ _ => ⟨0,by decide,fun i hi => by omega⟩⟩
  | succ n ih =>
    obtain ⟨A,old,hit⟩ := ih
    obtain ⟨B,flip⟩ := clock n
    have twice (t : Nat) : t+2^(n+1)*P=(t+2^n*P)+2^n*P := by
      rw [Nat.pow_succ,Nat.mul_comm (2^n) 2,Nat.mul_assoc,Nat.two_mul]; omega
    refine ⟨max A B,?_,?_⟩
    · intro t ht i hi
      rw [twice]
      by_cases e : i=n
      · subst i; rw [flip _ (by omega),flip _ (by omega),Bool.not_not]
      · rw [old _ (by omega) _ (by omega),old _ (by omega) _ (by omega)]
    · intro t ht bits
      obtain ⟨u,hu,ok⟩ := hit t (by omega) bits
      by_cases yes : F n (t+u*P)=bits n
      · refine ⟨u,by rw [Nat.pow_succ]; omega,fun i hi => ?_⟩
        by_cases e : i=n
        · exact e ▸ yes
        · exact ok i (by omega)
      · refine ⟨u+2^n,by rw [Nat.pow_succ]; omega,fun i hi => ?_⟩
        rw [Nat.add_mul,← Nat.add_assoc]
        by_cases e : i=n
        · subst i
          rw [flip _ (by omega)]
          cases h : F n (t+u*P) <;> cases g : bits n <;> simp_all
        · rw [old _ (by omega) _ (by omega)]; exact ok i (by omega)

/-- There is a full binary family of edge labels over EACH fixed center phase
of a putative periodic tail. Prefix limits are taken at arbitrarily late
times on that very phase, never by changing seeds. -/
theorem periodic_phase_labels {F : Nat → Stream} {P T : Nat} (hp : 0<P)
    (clock : Clock F P) (per : ∀ t ≥ T, center (t+P)=center t)
    (a : Nat) (ha : T≤a) (bits : Stream) (N B : Nat) :
    ∃ t ≥ B, (∃ q, t=a+q*P) ∧ tail center t=tail center a ∧
      ∀ i<N, F i t=bits i := by
  obtain ⟨A,_,all⟩ := clock_block clock N
  let q := max A B
  let start := a+q*P
  have large : q≤q*P := Nat.le_mul_of_pos_right _ hp
  obtain ⟨u,_,ok⟩ := all start (by dsimp [start,q] at *; omega) bits
  have eq : start+u*P=a+(q+u)*P := by simp [start,Nat.add_mul,Nat.add_assoc]
  refine ⟨start+u*P,by dsimp [start,q] at *; omega,⟨q+u,eq⟩,?_,ok⟩
  funext j
  have e := periodic_mul per (q+u) (a+j) (by omega)
  simpa [tail,eq,Nat.add_right_comm a] using e

/-- A countable catalogue of proposed limiting edge labels necessarily misses
one label over the same center phase. No shift of phase is needed. -/
theorem missing_catalogue_label {F : Nat → Stream} {P T : Nat} (hp : 0<P)
    (clock : Clock F P) (per : ∀ t ≥ T, center (t+P)=center t)
    (a : Nat) (ha : T≤a) (catalogue : Nat → Stream) :
    ∃ bits : Stream, (∀ j, bits≠catalogue j) ∧ ∀ N B, ∃ t≥B,
      tail center t=tail center a ∧ ∀ i<N, F i t=bits i := by
  let bits := fun j => !(catalogue j j)
  refine ⟨bits,fun j e => ?_,fun N B => ?_⟩
  · have h := congrFun e j
    cases c : catalogue j j <;> simp [bits,c] at h
  · obtain ⟨t,late,_,same,ok⟩ := periodic_phase_labels hp clock per a ha bits N B
    exact ⟨t,late,same,ok⟩


private theorem even_read (x : Int → Bool) (t : Nat) : readPair x (2*t)=evol x t 0 := by
  simp [readPair]
private theorem odd_read (x : Int → Bool) (t : Nat) :
    readPair x (2*t+1)=Rule30FiniteMaskedJen.orCol x 0 t := by
  simp [readPair, show (2*t+1)/2=t by omega]

/-- At one nearby age ALL low-cost rows reproducing the center window give a
wrong neighbor reading at a white phase. Different rows may fail at different
offsets. Neither the period nor the starting age enters the window bound. -/
theorem forced_white_mask_errors (k : Nat) : ∃ N, 0<N ∧ ∀ A, center A=true →
    ∃ a≤N, ∀ s : List Int, s.length≤k →
      (∀ j<N, trace (line s) j=center (A+a+j)) →
      ∃ j<N, center (A+a+j)=false ∧ evol (line s) j 1≠cell (A+a+j) 1 := by
  obtain ⟨N,pos,mem⟩ := universal_pair_memory k
  refine ⟨N,pos,fun A black => ?_⟩
  let b := tail (readPair seed) (2*A)
  have cb (t : Nat) : readPair seed (2*t)=center t := by rw [even_read,evol_seed]; rfl
  have mb (t : Nat) : readPair seed (2*t+1)=(center t || cell t 1) := by
    rw [odd_read]; simp only [Rule30FiniteMaskedJen.orCol,evol_seed]; rfl
  obtain ⟨a,ha,bad⟩ := mem b (by simpa [b,tail,cb] using black)
  refine ⟨a,ha,fun s size ok => ?_⟩
  apply Classical.byContradiction; intro none
  apply bad s size
  intro u hu
  let j := u/2
  have hj : j<N := by dsimp [j]; omega
  by_cases parity : u%2=0
  · have e : u=2*j := by dsimp [j]; omega
    simp only [e,even_read,tail,b,show 2*A+(2*a+2*j)=2*(A+a+j) by omega,cb]
    exact ok j hj
  · have e : u=2*j+1 := by dsimp [j]; omega
    simp only [e,tail,b,show 2*A+(2*a+(2*j+1))=2*(A+a+j)+1 by omega]
    rw [mb,odd_read]
    change (trace (line s) j || evol (line s) j 1) = _
    rw [ok _ hj]
    cases h : center (A+a+j) with
    | true => rfl
    | false =>
      have eq : evol (line s) j 1=cell (A+a+j) 1 :=
        Classical.byContradiction (fun ne => none ⟨j,hj,h,ne⟩)
      simp [eq]

/-- If the singleton were periodic, the true masked input would escape ALL
center-minimizers within bounded windows on every sufficiently late interval. -/
theorem periodic_minimizer_separation {P T : Nat} (hp : 0<P)
    (per : ∀ t ≥ T, center (t+P)=center t) :
    ∃ K N, 0<N ∧ ∀ A ≥ T, ∃ t, A≤t ∧ t≤A+P+N ∧
      Budget (fromAge t) K ∧ ∀ s : List Int, s.length≤K → trace (line s)=fromAge t →
        ∃ j<N, center (t+j)=false ∧ evol (line s) j 1≠cell (t+j) 1 := by
  let K := 2*(T+P)-1
  obtain ⟨N,pos,err⟩ := forced_white_mask_errors K
  refine ⟨K,N,pos,fun A hA => ?_⟩
  obtain ⟨v,hv,bv⟩ := singleton_black_cofinal A
  let r := (v-A)%P
  have hr : r<P := Nat.mod_lt _ hp
  have decomp : v=(A+r)+(v-A)/P*P := by
    have e := Nat.mod_add_div (v-A) P
    rw [Nat.mul_comm P] at e
    dsimp [r]; omega
  have black' : center (A+r)=true := (periodic_mul per ((v-A)/P) (A+r) (by omega)).symm.trans
    (by simpa only [← decomp] using bv)
  obtain ⟨a,ha,fail⟩ := err (A+r) black'
  refine ⟨A+r+a,by omega,by omega,?_,fun s size eq => fail s size (fun j _ => congrFun eq j)⟩
  obtain ⟨j,small,same,_⟩ := periodic_cost_classes T P hp per (A+r+a)
  obtain ⟨s,sz,eq⟩ := Bridge.actualBudget j
  exact ⟨s,by dsimp [K]; omega,eq.trans same.symm⟩


/-- In the hypothetical periodic case the closed singleton language contains
only genuine time shifts, including the finite transient. -/
theorem periodic_language_exact {T P : Nat} (hp : 0<P)
    (per : ∀ t≥T, center (t+P)=center t) (b : Stream) :
    OrbitLanguage center b ↔ ∃ j<T+P, tail center j=b := by
  constructor
  · intro mem
    have many : Bridge.Often (fun n => ∃ j ∈ List.range (T+P), Fits (tail center j) b n) := by
      intro N
      obtain ⟨i,hit⟩ := mem N
      obtain ⟨j,early,same,_⟩ := periodic_cost_classes T P hp per i
      exact ⟨N,Nat.le_refl _,j,List.mem_range.mpr early,fun u hu => (congrFun same u).symm.trans (hit u hu)⟩
    obtain ⟨j,early,recur⟩ := Bridge.finiteChoice _ _ many
    refine ⟨j,List.mem_range.mp early,funext (fun u => ?_)⟩
    obtain ⟨N,late,fit⟩ := recur (u+1)
    exact fit u (by omega)
  · rintro ⟨j,_,eq⟩ n
    exact ⟨j,fun u _ => congrFun eq u⟩

/-- Periodicity would give a uniform finite distinguishing horizon for every
tail, so distinct bounded-cost center histories cannot accumulate within this
closed language. -/
theorem no_distinct_phase_accumulation {T P : Nat} (hp : 0<P)
    (per : ∀ t≥T, center (t+P)=center t) (b : Stream) :
    ¬∀ n, ∃ c, OrbitLanguage center c ∧ c≠b ∧ Fits c b n := by
  intro all
  have many : Bridge.Often (fun n => ∃ j∈List.range (T+P), tail center j≠b ∧ Fits (tail center j) b n) := by
    intro n
    obtain ⟨c,mem,ne,fit⟩ := all n
    obtain ⟨j,h,rfl⟩ := (periodic_language_exact hp per c).mp mem
    exact ⟨n,Nat.le_refl _,j,List.mem_range.mpr h,ne,fit⟩
  obtain ⟨j,_,f⟩ := Bridge.finiteChoice _ _ many
  obtain ⟨_,_,ne,_⟩ := f 0
  apply ne
  funext u
  obtain ⟨N,h,_,fit⟩ := f (u+1)
  exact fit u (by omega)


/-- The first n edge readings recover the sampled time modulo 2^n. -/
theorem clock_detects_elapsed_phase {F : Nat → Stream} {P : Nat} (clock : Clock F P) (n : Nat) :
    ∃ A, ∀ t≥A, ∀ q, (∀ i<n, F i (t+q*P)=F i t) ↔ 2^n ∣ q := by
  induction n with
  | zero => exact ⟨0,fun _ _ q => ⟨fun _ => ⟨q,by simp⟩,fun _ i h => by omega⟩⟩
  | succ n ih =>
    obtain ⟨A,old⟩ := ih
    obtain ⟨B,flip⟩ := clock n
    obtain ⟨C,ret,_⟩ := clock_block clock (n+1)
    refine ⟨max A (max B C),fun t late q => ⟨?_,?_⟩⟩
    · intro same
      obtain ⟨u,e⟩ := (old t (by omega) q).mp (fun i hi => same i (by omega))
      by_cases even : u%2=0
      · refine ⟨u/2,?_⟩
        rw [Nat.pow_succ,Nat.mul_assoc,show 2*(u/2)=u by omega,e]
      · have jump : q*P=(2*(u/2)+1)*(2^n*P) := by
          rw [show 2*(u/2)+1=u by omega,← Nat.mul_assoc,Nat.mul_comm u,e]
        have rev := apply_add_odd_mul_of_antiperiodic flip (t:=t) (by omega) (u/2)
        have eq := same n (by omega)
        rw [jump,rev] at eq
        cases h : F n t <;> simp [h] at eq
    · rintro ⟨q,hq⟩ i hi
      have e := periodic_mul (f:=F i) (T:=C) (P:=2^(n+1)*P)
        (fun t ht => ret _ ht i hi) q t (by omega)
      simpa only [hq,Nat.mul_comm (2^(n+1)) q,Nat.mul_assoc] using e

/-- On every stride P the two advancing edges induce exactly the same
equivalence relation on ages at each selected clock depth. -/
theorem synchronized_edge_partitions (P : Nat) (hp : 0<P) :
    ∃ l r : Nat → Nat, ∀ n, ∃ A, ∀ t≥A, ∀ q,
      ((∀ i<n, D (l i) (t+q*P)=D (l i) t) ↔
        (∀ i<n, R (r i) (t+q*P)=R (r i) t)) ∧
      ((∀ i<n, D (l i) (t+q*P)=D (l i) t) ↔ 2^n ∣ q) := by
  obtain ⟨l,r,cl,cr⟩ := two_edge_clocks P hp
  refine ⟨l,r,fun n => ?_⟩
  obtain ⟨A,hl⟩ := clock_detects_elapsed_phase cl n
  obtain ⟨B,hr⟩ := clock_detects_elapsed_phase cr n
  exact ⟨max A B,fun t ht q => ⟨(hl t (by omega) q).trans (hr t (by omega) q).symm,hl t (by omega) q⟩⟩

/-- At length at most 2k the all-black self-loop survives even with the mask
attached: a finite alternating spatial stripe supplies the entire local edge. -/
theorem all_black_pair_cost (N k : Nat) :
    (∃ s : List Int, s.length≤k ∧ Fits (readPair (line s)) (fun _ => true) (2*N)) ↔
    (N+1)/2≤k := by
  rw [← sharp_black_prefix]
  constructor
  · rintro ⟨s,sz,ok⟩
    exact ⟨s,sz,fun t ht => (even_read _ _).symm.trans (ok (2*t) (by omega))⟩
  · rintro ⟨s,sz,ok⟩
    refine ⟨s,sz,fun u hu => ?_⟩
    let t := u/2
    have h : evol (line s) t 0=true := ok t (by dsimp [t]; omega)
    by_cases par : u%2=0
    · rw [show u=2*t by dsimp [t]; omega,even_read,h]
    · rw [show u=2*t+1 by dsimp [t]; omega,odd_read]
      simp [Rule30FiniteMaskedJen.orCol,h]


/-- Cross-configuration version of finite masked reconstruction. The last
observation is a center reading; the last mask is unnecessary. -/
theorem pair_recovers_left (x y : Int → Bool) (m : Nat)
    (obs : Fits (readPair x) (readPair y) (2*m+1)) (d : Nat) (hd : d≤m) :
    x (-(d:Int))=y (-(d:Int)) := by
  have step (k : Nat) : ∀ s, s+k≤m →
      evol x s (-(k:Int))=evol y s (-(k:Int)) ∧
        (s+k<m → Rule30FiniteMaskedJen.orCol x (-(k:Int)) s=Rule30FiniteMaskedJen.orCol y (-(k:Int)) s) := by
    induction k with
    | zero =>
      intro s h
      exact ⟨by simpa [even_read] using obs (2*s) (by omega),
        fun hs => by simpa [odd_read] using obs (2*s+1) (by omega)⟩
    | succ k ih =>
      intro s hs
      have curr : evol x s (-((k+1:Nat):Int))=evol y s (-((k+1:Nat):Int)) := by
        rw [show -((k+1:Nat):Int)= -(k:Int)-1 by omega,
          Rule30FiniteMaskedJen.evol_left',Rule30FiniteMaskedJen.evol_left',
          (ih (s+1) (by omega)).1,(ih s (by omega)).2 (by omega)]
      refine ⟨curr,fun _ => ?_⟩
      unfold Rule30FiniteMaskedJen.orCol
      rw [curr,show -((k+1:Nat):Int)+1= -(k:Int) by omega,(ih s (by omega)).1]
  exact (step d 0 (by omega)).1

private theorem clock_indices_injective (l : Nat → Nat) {P : Nat}
    (clk : Clock (fun i => D (l i)) P) {i j : Nat} (eq : l i=l j) : i=j := by
  apply Classical.byContradiction; intro ne
  obtain ⟨A,_,hit⟩ := clock_block clk (max i j+1)
  obtain ⟨u,_,ok⟩ := hit A (Nat.le_refl _) (fun n => decide (n=i))
  have a := ok i (by omega)
  have b := ok j (by omega)
  rw [eq] at a
  simp [show j≠i by omega] at b
  simp [b] at a

/-- Quantitative, phase-specific cost escape for the actual singleton.
Every 2^n stride-P samples contain an age where a finite joint observation
forces at least n black ancestors, even if the candidate's right half is free. -/
theorem phasewise_ancestral_cost (P n : Nat) (hp : 0<P) :
    ∃ A, ∀ t≥A, ∃ u<2^n, ∀ s : List Int,
      Fits (readPair (line s)) (readPair (cell (t+u*P))) (2*(t+u*P)+1) → n≤s.length := by
  obtain ⟨l,_,cl,_⟩ := two_edge_clocks P hp
  obtain ⟨A,_,hit⟩ := clock_block cl n
  have cap (h : Nat) : ∃ M, ∀ i<h, l i≤M := by
    induction h with
    | zero => exact ⟨0,fun _ z => by omega⟩
    | succ h ih =>
      obtain ⟨M,bound⟩ := ih
      exact ⟨max M (l h),fun i hi => by
        by_cases e : i=h
        · subst i; omega
        · have := bound i (by omega); omega⟩
  obtain ⟨M,bound⟩ := cap n
  refine ⟨max M A,fun t large => ?_⟩
  obtain ⟨u,hu,all⟩ := hit t (by omega) (fun _ => true)
  refine ⟨u,hu,fun s obs => ?_⟩
  let age := t+u*P
  let pos := fun i : Nat => (l i : Int) - age
  have distinct : ((List.range n).map pos).Nodup :=
    List.Pairwise.map pos (fun a b (ne : a≠b) h => ne (clock_indices_injective l cl
      (by dsimp [pos] at h; omega))) List.nodup_range
  have sub : (List.range n).map pos ⊆ s := by
    intro p mem
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
    have ib := List.mem_range.mp hi
    have eb := bound i ib
    have recovered := pair_recovers_left _ _ age obs (age-l i) (by omega)
    have idx : -((age-l i : Nat):Int)=pos i := by dsimp [pos,age] at *; omega
    rw [idx] at recovered
    have bit : line s (pos i)=true := recovered.trans (all i ib)
    simpa [line] using bit
  simpa using List.Nodup.length_le_of_subset distinct sub

/-- The finite ambiguity examples already in the kit have different masked
right inputs even though BOTH their center prefixes and left edges agree. -/
theorem finite_mask_ambiguity (H : Nat) :
    ∃ x y : Int → Bool, Rule30PeriodTwoSideways.FinConfig x ∧ Rule30PeriodTwoSideways.FinConfig y ∧
      Rule30TraceEdge.HasLeftEdge x (-3) ∧ Rule30TraceEdge.HasLeftEdge y (-3) ∧
      Fits (trace x) (trace y) H ∧
      Rule30FiniteMaskedJen.orCol x 0 0 ≠ Rule30FiniteMaskedJen.orCol y 0 0 := by
  obtain ⟨x,y,fx,fy,ex,ey,diff,eq⟩ := Rule30TraceAmbiguity.arbitrarily_long_finite_left_ambiguity (H+2)
  refine ⟨x,y,fx,fy,ex,ey,fun t ht => eq t (by omega),fun same => diff ?_⟩
  change evol x 0 (0-1) = evol y 0 (0-1)
  rw [Rule30FiniteMaskedJen.evol_left',Rule30FiniteMaskedJen.evol_left',eq 1 (by omega),same]


def MaskedCycle (k N : Nat) := ∃ b : Stream, b 0=true ∧
  (∃ p, 0<p ∧ ∀ i, b (i+2*p)=b i) ∧
  ∀ a, ∃ s : List Int, s.length≤k ∧ Fits (readPair (line s)) (tail b (2*a)) (2*N)

/-- An all-budget sufficient length for the paired overlap graphs, together
with a necessary lower bound for any such length. N counts physical ticks. -/
theorem masked_cycle_depth (k : Nat) :
    (∃ N, 0<N ∧ ¬MaskedCycle k N) ∧ (∀ N, ¬MaskedCycle k N → 2*k<N) := by
  constructor
  · obtain ⟨N,positive,barrier⟩ := universal_pair_memory k
    refine ⟨N,positive,?_⟩
    rintro ⟨b,one,_,all⟩
    obtain ⟨a,_,stop⟩ := barrier b one
    obtain ⟨s,sz,ok⟩ := all a
    exact stop _ sz ok
  · intro N depth
    apply Classical.byContradiction; intro small
    obtain ⟨s,sz,fits⟩ := (all_black_pair_cost N k).mpr (by omega)
    exact depth ⟨fun _ => true,rfl,⟨1,by decide,fun _ => rfl⟩,fun _ => ⟨s,sz,fits⟩⟩

end Rule30Submission.SingletonRigidity
