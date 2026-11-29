import R036
import Ruliology.CellularAutomata.Rule30WhitePulse

namespace Rule30Submission.EastBand
open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30WhitePulse

/-- In an initially white eastern cone, the first black drive bit travels
east at unit speed, independent of every subsequent drive bit. -/
theorem injected (u : Nat→Nat→Bool) (law : ∀ t j,u (t+1) (j+1)=rule (u t j) (u t (j+1)) (u t (j+2)))
    (s k : Nat) (seed : ∀ j,1≤j → j≤s+2*k → u 0 j=false)
    (pre : ∀ t,t<s → u t 0=false) (fire : u s 0=true) : u (s+k) k=true := by
  have blank (t j : Nat) (distance : t+j≤s+2*k) (early : t<s+j) : u t j=false := by
    induction t generalizing j with
    | zero =>
      cases j with
      | zero => exact pre 0 (by omega)
      | succ j => exact seed _ (by omega) (by omega)
    | succ t ih =>
      cases j with
      | zero => exact pre _ (by omega)
      | succ j =>
        rw [law,ih j (by omega) (by omega),ih (j+1) (by omega) (by omega),
          ih (j+2) (by omega) (by omega)]; rfl
  have front (z : Nat) (cap : z≤k) : u (s+z) z=true := by
    induction z with
    | zero => simpa using fire
    | succ z ih =>
      rw [Nat.add_succ,law,ih (by omega),blank (s+z) (z+1) (by omega) (by omega),
        blank (s+z) (z+2) (by omega) (by omega)]; rfl
  exact front k le_rfl

private theorem whole (x : Int→Bool) (i : Int) (a s k : Nat)
    (seed : ∀ j,1≤j → j≤s+2*k → evol x a (i+j)=false)
    (pre : ∀ t,t<s → evol x (a+t) i=false) (fire : evol x (a+s) i=true) :
    evol x (a+(s+k)) (i+k)=true := by
  let u (t j : Nat):=evol x (a+t) (i+j)
  apply injected u _ s k (by simpa [u] using seed) (by simpa [u] using pre) (by simpa [u] using fire)
  intro t j
  simp only [u,evol,
    show i+((j+1:Nat):Int)-1=i+j by omega,show i+((j+1:Nat):Int)+1=i+((j+2:Nat):Int) by omega]
  rfl

private theorem first_of (f : Nat→Bool) (P : Nat) (hit : ∃ s<P,f s=true) :
    ∃ s<P,f s=true ∧ ∀ v<s,f v=false := by
  classical
  let s:=Nat.find hit
  have data:=Nat.find_spec hit
  refine ⟨s,data.1,data.2,fun v less=>?_⟩
  cases bit : f v with
  | false => rfl
  | true => exact False.elim (Nat.find_min hit less ⟨by omega,bit⟩)

/-- Two consecutive visits cannot both leave the whole first 2P eastern
cells white when their intervening boundary word contains a black cell.
Periodicity and bounded support are unnecessary. -/
theorem two_visits (x : Int→Bool) (i : Int) (a P : Nat)
    (hit : ∃ s<P,evol x (a+s) i=true) :
    (∃ j : Nat,1≤j ∧ j≤2*P ∧ evol x a (i+j)=true) ∨
    ∃ j : Nat,1≤j ∧ j≤P ∧ evol x (a+P) (i+j)=true := by
  classical
  by_cases old : ∃ j : Nat,1≤j ∧ j≤2*P ∧ evol x a (i+j)=true
  · exact Or.inl old
  obtain ⟨s,early,on,off⟩:=first_of _ P hit
  have vac (j : Nat) (lo : 1≤j) (hi : j≤s+2*(P-s)) : evol x a (i+j)=false := by
    cases e : evol x a (i+j) with
    | false => rfl
    | true => exact False.elim (old ⟨_,lo,by omega,e⟩)
  refine Or.inr ⟨P-s,by omega,by omega,?_⟩
  simpa only [show s+(P-s)=P by omega] using whole x i a s (P-s) vac off on

private theorem repeat_ (x : Int→Bool) (i : Int) (a P : Nat)
    (per : ∀ t≥a,evol x (t+P) i=evol x t i) (n q : Nat) :
    evol x (a+n*P+q) i=evol x (a+q) i := by
  rw [show a+n*P+q=(a+q)+n*P by omega]
  exact periodic_mul (f:=fun t=>evol x t i) per n _ (by omega)

private theorem captured (x : Int→Bool) (i : Int) (a r m j : Nat) (wide : 10*m+11≤r)
    (per : ∀t≥a,evol x (t+(r+m)) i=evol x t i)
    (white : ∀ n k,k<r → evol x (a+n*(r+m)+k) i=false)
    (pos : 0<j) (early : j-1+9*(m+1)≤r) (on : evol x a (i+j)=true) :
    EventuallyPeriodic (fun t=>evol x t (i+1)) := by
  apply periodic_neighbour_of_early_black x i a r m (j-1) wide per white _ early
  apply black_reaches_boundary
  · intro k h; simpa using white 0 k (by omega)
  · simpa only [Nat.sub_add_cancel (show 1≤j by omega)] using on

/-- A periodic white block followed by an arbitrary m-tick word. If the
initial eastern cone is white, the pulse itself supplies a black site in
the next cycle, entering the official synchronizing regime. -/
theorem vacuum_capture (x : Int→Bool) (i : Int) (a r m s : Nat) (inside : s<m)
    (wide : 10*m+11≤r) (per : ∀t≥a,evol x (t+(r+m)) i=evol x t i)
    (pre : ∀ k<r+s,evol x (a+k) i=false) (fire : evol x (a+(r+s)) i=true)
    (vac : ∀ j : Nat,1≤j → j≤r+2*m-s → evol x a (i+j)=false) :
    EventuallyPeriodic (fun t=>evol x t (i+1)) := by
  let P:=r+m
  have hit:=whole x i a (r+s) (m-s) (fun j lo hi=>vac j lo (by omega)) pre fire
  have on : evol x (a+P) (i+((m-s:Nat):Int))=true := by
    simpa only [show r+s+(m-s)=P by dsimp [P];omega] using hit
  have w (n k : Nat) (h : k<r) : evol x ((a+P)+n*(r+m)+k) i=false := by
    rw [show (a+P)+n*(r+m)+k=a+(n+1)*(r+m)+k by dsimp [P];rw [Nat.succ_mul];omega,
      repeat_ _ _ _ _ per]
    exact pre k (by omega)
  exact captured x i (a+P) r m (m-s) wide (fun t ht=>per t (by omega)) w
    (by omega) (by omega) on

/-- A nonperiodic first neighbour requires an actual first black in a
band of width at most 11m+9. This tests both near and distant initial
fronts, uniformly over all tails and all arrangements of the pulse. -/
theorem confining_band (x : Int→Bool) (i : Int) (a r m s : Nat) (inside : s<m)
    (wide : 10*m+11≤r) (per : ∀t≥a,evol x (t+(r+m)) i=evol x t i)
    (pre : ∀ k<r+s,evol x (a+k) i=false) (fire : evol x (a+(r+s)) i=true)
    (divergent : ¬EventuallyPeriodic (fun t=>evol x t (i+1))) :
    ∃ j : Nat,1≤j ∧ r<j-1+9*(m+1) ∧ j≤r+2*m-s ∧
      evol x a (i+j)=true ∧ ∀ p,1≤p → p<j → evol x a (i+p)=false := by
  classical
  have occupied : ∃ j : Nat,1≤j ∧ j≤r+2*m-s ∧ evol x a (i+j)=true := by
    by_contra! no
    exact divergent (vacuum_capture x i a r m s inside wide per pre fire (fun j lo hi=>by simpa using no j lo hi))
  let j:=Nat.find occupied
  have hj:=Nat.find_spec occupied
  change 1≤j ∧ j≤r+2*m-s ∧ evol x a (i+j)=true at hj
  have w (n k : Nat) (h : k<r) : evol x (a+n*(r+m)+k) i=false := by
    rw [repeat_ _ _ _ _ per]
    exact pre k (by omega)
  refine ⟨j,hj.1,?_,hj.2.1,hj.2.2,fun p pos less=>?_⟩
  · by_contra! early
    exact divergent (captured x i a r m j wide per w hj.1 early hj.2.2)
  · cases hp : evol x a (i+p) with
    | false => rfl
    | true => exact False.elim (Nat.find_min occupied less ⟨pos,by omega,hp⟩)

/-- Uniform in the arrangement of a fixed finite eastern seed and of the
m-bit pulse. Its support radius alone enters the linear padding bound. -/
theorem finite_capture (x : Int→Bool) (i : Int) (a r m s K : Nat) (inside : s<m)
    (wide : 10*m+11≤r) (size : K+9*(m+1)≤r)
    (per : ∀t≥a,evol x (t+(r+m)) i=evol x t i)
    (pre : ∀ k<r+s,evol x (a+k) i=false) (fire : evol x (a+(r+s)) i=true)
    (finite : ∀ j : Nat,K<j → evol x a (i+j)=false) :
    EventuallyPeriodic (fun t=>evol x t (i+1)) := by
  by_contra bad
  obtain ⟨j,pos,late,_,on,_⟩:=confining_band x i a r m s inside wide per pre fire bad
  have larger : K<j := by omega
  rw [finite j larger] at on
  contradiction


/-- At every period start in a putative singleton history, the nearest
eastern black cell must stay in the same narrow band. This is the actual
singleton conclusion obtained by applying Jen to the neighbour. -/
theorem singleton_cycles (a r m s : Nat) (inside : s<m) (wide : 10*m+11≤r)
    (per : ∀ t≥a,cell (t+(r+m)) 0=cell t 0)
    (pre : ∀ k<r+s,cell (a+k) 0=false) (fire : cell (a+(r+s)) 0=true) (n : Nat) :
    ∃ j : Nat,1≤j ∧ r<j-1+9*(m+1) ∧ j≤r+2*m-s ∧ cell (a+n*(r+m)) j=true ∧
      ∀ p,1≤p → p<j → cell (a+n*(r+m)) p=false := by
  let A:=a+n*(r+m)
  have seedPer (t : Nat) (late : a≤t) : evol Rule30Realization.seed (t+(r+m)) 0=
      evol Rule30Realization.seed t 0 := by simpa only [evol_seed] using per t late
  have transfer (k : Nat) : evol Rule30Realization.seed (A+k) 0=cell (a+k) 0 :=
    (repeat_ _ _ _ _ seedPer n k).trans (evol_seed _ _)
  have notBoth : ¬EventuallyPeriodic (fun t=>evol Rule30Realization.seed t (0+1)) := by
    intro h
    apply Rule30Jen.not_adjacent 0 ⟨a,r+m,by omega,per⟩
    simpa only [evol_seed] using h
  have band:=confining_band Rule30Realization.seed 0 A r m s inside wide
    (fun t ht=>seedPer t (by dsimp [A] at ht;omega)) (fun k small=>(transfer k).trans (pre k small))
    ((transfer _).trans fire) notBoth
  simpa only [evol_seed,Int.zero_add,A] using band


/-- Direct driven-half version. This includes the single fixed blank
eastern seed K=0, for any permissible black-containing pulse. -/
theorem finite_drive (R : Int→Bool) (clock : Nat→Bool) (r m s K : Nat)
    (inside : s<m) (wide : 10*m+11≤r) (size : K+9*(m+1)≤r)
    (per : ∀ t,clock (t+(r+m))=clock t) (pre : ∀ k<r+s,clock k=false)
    (fire : clock (r+s)=true) (finite : ∀ j : Nat,K<j → R j=false) :
    EventuallyPeriodic (fun t=>Preload.site R clock t 1) := by
  let x:=conf R clock
  have driver:=realize R clock
  have lock:=finite_capture x 0 0 r m s K inside wide size
    (fun t _=>(driver.2 _).trans ((per t).trans (driver.2 t).symm))
    (fun t h=>by rw [Nat.zero_add,driver.2];exact pre t h)
    (by rw [Nat.zero_add,driver.2];exact fire)
    (fun j late=>by
      change x (0+(j:Int))=false
      rw [Int.zero_add]
      exact (driver.1 _ (by omega)).trans (finite _ late))
  have same (t : Nat) : evol x t (0+1)=Preload.site R clock t 1 := by
    change evol (conf R clock) t 1=rh R clock t 1
    rw [evol_conf,ite_eq_left (by decide)]
  exact (show (fun t=>evol x t (0+1))=(fun t=>Preload.site R clock t 1) by funext t; exact same t) ▸ lock

end Rule30Submission.EastBand
