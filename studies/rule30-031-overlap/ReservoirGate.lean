import ReservoirBranch

namespace Rule30Submission.ReservoirGate
open Ruliology.CellularAutomata Rule30Jen Rule30MaskedJen
open Rule30Submission.ReservoirBranch

private theorem period_drive (N P i j : Nat) (lt : i<j)
    (per : ∀ t≥N,cell (t+P) 0=cell t 0) (s : Nat) :
    cell (N+i*P+s) 0=cell (N+j*P+s) 0 := by
  have e:=periodic_mul (f:=fun t=>cell t 0) per (j-i) (N+i*P+s) (by omega)
  have add : i*P+(j-i)*P=j*P := by rw [←Nat.add_mul,show i+(j-i)=j by omega]
  rw [show N+i*P+s+(j-i)*P=N+j*P+s by omega] at e
  exact e.symm

/-- A repeated k-bit eastern state at a prescribed phase has two genuinely
    distinct k-bit successors one period later. Width k≥P ensures that the
    state already determines the first eastern bit between successive strobes. -/
theorem successors (k N P : Nat) (wide : P≤k) (pos : 0<P)
    (per : ∀t≥N,cell (t+P) 0=cell t 0) :
    ∃ i j : Nat,i<j ∧ ReservoirBranch.prefix k (N+i*P)=ReservoirBranch.prefix k (N+j*P) ∧
      ReservoirBranch.prefix k (N+i*P+P)≠ReservoirBranch.prefix k (N+j*P+P) := by
  let state (i : Nat) := ReservoirBranch.prefix k (N+i*P)
  obtain ⟨i,j,lt,same⟩:=Set.finite_univ.exists_lt_map_eq_of_forall_mem
    (f:=state) (fun _=>Set.mem_univ _)
  by_contra blocked
  have next (a b : Nat) (less : a<b) (eqn : state a=state b) : state (a+1)=state (b+1) := by
    by_contra neq
    apply blocked
    refine ⟨a,b,less,eqn,?_⟩
    simpa only [state,Nat.succ_mul,Nat.add_assoc] using neq
  have all (n : Nat) : state (i+n)=state (j+n) := by
    induction n with
    | zero => simpa using same
    | succ n ih => exact next (i+n) (j+n) (by omega) ih
  let A:=N+i*P
  let B:=N+j*P
  have drive (s : Nat) : cell (A+s) 0=cell (B+s) 0 := period_drive _ _ _ _ lt per s
  have observer (s : Nat) : cell (A+s) 1=cell (B+s) 1 := by
    let n:=s/P
    let e:=s%P
    have d:=Nat.mod_add_div s P
    have decomp : n*P+e=s := by dsimp [n,e]; rw [Nat.mul_comm]; omega
    have es : e<P := Nat.mod_lt _ pos
    have align (h : Nat) : cell (A+n*P+h) 0=cell (B+n*P+h) 0 := by
      simpa only [Nat.add_assoc] using drive (n*P+h)
    have w : ReservoirBranch.prefix k (A+n*P)=ReservoirBranch.prefix k (B+n*P) := by
      simpa only [state,A,B,Nat.add_mul,Nat.add_assoc] using all n
    have h:=triangle _ _ _ align w e 1 (by omega)
    simpa only [Nat.cast_one,Nat.add_assoc,decomp] using h
  apply window_jen (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right lt pos) N)
    (fun s _=>drive s)
  intro s _
  change (cell (A+s) 0 || cell (A+s) 1) = (cell (B+s) 0 || cell (B+s) 1)
  rw [drive,observer]

private theorem first {p : Nat→Prop} (P : Nat) (a : p 0) (b : ¬p P) :
    ∃ s<P,p s ∧ ¬p (s+1) := by
  induction P with
  | zero => exact (b a).elim
  | succ P ih =>
    by_cases h:p P
    · exact ⟨P,by omega,h,b⟩
    · obtain ⟨s,l,u,v⟩:=ih h
      exact ⟨s,by omega,u,v⟩

private theorem inbound (k A B : Nat) (pos : 0<k)
    (ctr : cell A 0=cell B 0)
    (same : ReservoirBranch.prefix k A=ReservoirBranch.prefix k B)
    (change_ : ReservoirBranch.prefix k (A+1)≠ReservoirBranch.prefix k (B+1)) :
    cell A (k:Int)=false ∧ cell B (k:Int)=false ∧
    cell A ((k:Int)+1)≠cell B ((k:Int)+1) ∧ cell (A+1) (k:Int)≠cell (B+1) (k:Int) := by
  have at_ (z : Nat) (bound : z≤k) : cell A (z:Int)=cell B (z:Int) := by
    cases z with
    | zero => exact ctr
    | succ z => exact congrFun same ⟨z,by omega⟩
  have live : cell (A+1) (k:Int)≠cell (B+1) (k:Int) := by
    intro stop
    apply change_
    funext i
    by_cases e:i.val+1=k
    · simpa only [ReservoirBranch.prefix,e] using stop
    · have l:=at_ i.val (by omega)
      have m:=at_ (i.val+1) (by omega)
      have r:=at_ (i.val+2) (by omega)
      simp only [ReservoirBranch.prefix,cell,Nat.cast_succ,add_sub_cancel_right]
      simp only [Nat.cast_succ] at m r
      rw [l,m,r]
  obtain ⟨z,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt pos)
  have left_:=at_ z (by omega)
  have mid:=at_ (z+1) (by omega)
  have r:=live
  change rule (cell A ((z+1:Nat)-1:Int)) _ _ ≠rule (cell B ((z+1:Nat)-1:Int)) _ _ at r
  simp only [Nat.cast_succ,add_sub_cancel_right] at mid r ⊢
  rw [left_,mid] at r
  have gates : cell B ((z:Int)+1)=false ∧ cell A ((z:Int)+1+1)≠cell B ((z:Int)+1+1) :=
    (by decide : ∀ a b c d : Bool, rule a b c≠rule a b d → b=false ∧ c≠d) _ _ _ _ r
  exact ⟨mid.trans gates.1,gates.1,gates.2,live⟩

/-- Real inward transfer on every eastern cut k≥P. Starting at two equal
    phase-matched prefixes, the first internal mismatch enters site k
    across a white Rule 30 gate while every site 1,...,k still agrees. -/
theorem active_gate (k N P : Nat) (wide : P≤k) (pos : 0<P)
    (per : ∀t≥N,cell (t+P) 0=cell t 0) :
    ∃ i j : Nat,i<j ∧ ReservoirBranch.prefix k (N+i*P)=ReservoirBranch.prefix k (N+j*P) ∧
      ∃ s<P,let A:=N+i*P+s; let B:=N+j*P+s
      ReservoirBranch.prefix k A=ReservoirBranch.prefix k B ∧
      cell A (k:Int)=false ∧ cell B (k:Int)=false ∧
      cell A ((k:Int)+1)≠cell B ((k:Int)+1) ∧ cell (A+1) (k:Int)≠cell (B+1) (k:Int) := by
  obtain ⟨i,j,lt,same,change_⟩:=successors k N P wide pos per
  let prop_ (s : Nat) := ReservoirBranch.prefix k (N+i*P+s)=ReservoirBranch.prefix k (N+j*P+s)
  obtain ⟨s,bound,w,sw⟩:=first (p:=prop_) P (by simpa [prop_] using same) change_
  refine ⟨i,j,lt,same,s,bound,w,?_⟩
  refine inbound k (N+i*P+s) (N+j*P+s) (by omega) ?_ w ?_
  · exact period_drive _ _ _ _ lt per s
  · exact sw

/-- Given finite center agreement and an initial matching eastern prefix,
    the same two singleton ages have ordered first discrepancies on *every*
    interior eastern cut before a white-center, masked-neighbor mismatch.
    Arrival times increase strictly as the cut moves toward site one. -/
theorem ordered (A B k : Nat) (lt : A<B)
    (ctr : ∀s≤B,cell (A+s) 0=cell (B+s) 0)
    (initial : ReservoirBranch.prefix k A=ReservoirBranch.prefix k B) :
    ∃ w<B,cell (A+w) 0=false ∧ cell (A+w) 1≠cell (B+w) 1 ∧
    ∃ h : Fin k→Nat,
      (∀ i : Fin k,0<h i ∧ h i≤w ∧
        (∀ s<h i,ReservoirBranch.prefix (i.val+1) (A+s)=ReservoirBranch.prefix (i.val+1) (B+s)) ∧
        let s:=h i-1
        cell (A+s) ((i.val+1:Nat):Int)=false ∧ cell (B+s) ((i.val+1:Nat):Int)=false ∧
        cell (A+s) ((i.val+2:Nat):Int)≠cell (B+s) ((i.val+2:Nat):Int) ∧
        cell (A+h i) ((i.val+1:Nat):Int)≠cell (B+h i) ((i.val+1:Nat):Int)) ∧
      (∀ i j : Fin k,i.val+1=j.val → h j<h i) := by
  classical
  obtain ⟨w,bound,masked⟩ : ∃ w<B,orCol 0 (A+w)≠orCol 0 (B+w) := by
    by_contra! none
    exact window_jen lt ctr none
  have white : cell (A+w) 0=false ∧ cell (A+w) 1≠cell (B+w) 1 := by
    unfold orCol at masked
    rw [←ctr w (by omega)] at masked
    exact (by decide : ∀ a b c : Bool,(a||b)≠(a||c) → a=false ∧ b≠c) _ _ _ masked
  let mismatch (i : Fin k) (s : Nat) :=
    ReservoirBranch.prefix (i.val+1) (A+s)≠ReservoirBranch.prefix (i.val+1) (B+s)
  have witness (i : Fin k) : mismatch i w :=
    fun e=>white.2 (congrFun e ⟨0,by omega⟩)
  let h (i : Fin k) := Nat.find (show ∃ s,mismatch i s from ⟨w,witness i⟩)
  have first_ (i : Fin k) : mismatch i (h i) := Nat.find_spec _
  have prior (i : Fin k) (s : Nat) (early : s<h i) :
      ReservoirBranch.prefix (i.val+1) (A+s)=ReservoirBranch.prefix (i.val+1) (B+s) := by
    by_contra bad
    exact (Nat.find_min _ early) bad
  have positive (i : Fin k) : 0<h i := by
    by_contra! no
    have bad:=first_ i
    rw [show h i=0 by omega] at bad
    apply bad
    funext z
    simpa only [ReservoirBranch.prefix,Nat.add_zero] using congrFun initial ⟨z.val,by omega⟩
  have cap (i : Fin k) : h i≤w := Nat.find_min' _ (witness i)
  have arrival (i : Fin k) :=
    inbound (i.val+1) (A+(h i-1)) (B+(h i-1)) (by omega)
      (ctr _ (by have := cap i; omega)) (prior i _ (by have := positive i; omega))
  have gate (i : Fin k) := arrival i (by
    have p:=positive i
    simpa only [show A+(h i-1)+1=A+h i by omega,show B+(h i-1)+1=B+h i by omega] using first_ i)
  refine ⟨w,bound,white.1,white.2,h,?_,?_⟩
  · intro i
    have p:=positive i
    refine ⟨p,cap i,prior i,?_⟩
    simpa only [Nat.cast_succ,show A+(h i-1)+1=A+h i by omega,show B+(h i-1)+1=B+h i by omega] using gate i
  · intro i j step
    by_contra! late
    have pre:=prior j (h i-1) (by have := positive i; omega)
    have eqn:=congrFun pre ⟨i.val+1,by omega⟩
    exact (gate i).2.2.1 eqn

end Rule30Submission.ReservoirGate
