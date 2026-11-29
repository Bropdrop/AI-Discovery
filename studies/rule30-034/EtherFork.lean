import HistoricFront

namespace Rule30Submission.EtherFork
open _root_.Filter Topology Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission.LimitPair HistoricFront

/-- The verified period-36 ether extended to all integer times. -/
def reference (q : Int×Int) := RayEther.field (q.1%36).toNat q.2

private theorem align (n : Nat) (t x : Int) (age : 0≤((36*n:Nat):Int)+t) :
    RayEther.field (((36*n:Nat):Int)+t).toNat x=reference (t,x) := by
  have per : Function.Periodic (fun t:Nat=>RayEther.field t x) 36 := fun s=>RayEther.temporal s x
  rw [←per.map_mod_nat (((36*n:Nat):Int)+t).toNat]
  unfold reference
  congr 1
  omega

theorem dynamics : Obeys reference := by
  intro t x
  let n:=(-t).toNat+1
  have a : 0≤((36*n:Nat):Int)+t := by dsimp [n]; omega
  rw [←align n _ _ (by omega),←align n _ _ a,←align n _ _ a,←align n _ _ a,
    show (((36*n:Nat):Int)+(t+1)).toNat=(((36*n:Nat):Int)+t).toNat+1 by omega]
  exact RayEther.update _ _

theorem clock : (∀ t:Int,reference (t+36,0)=reference (t,0)) ∧
    reference (0,0)≠reference (2,0) := by
  constructor
  · intro t; unfold reference; rw [show (t+36)%36=t%36 by omega]
  · exact RayEther.nonconstant

private def trial (H : Nat) := Incoming.flip (RayEther.field 0) (H+1:Nat)
private def repair (H : Nat) := conf (trial H) (fun t=>RayEther.field t 0)

private theorem before (H t : Nat) (x : Int) (open_ : x+(t:Int)<(H:Int)+1) :
    evol (trial H) t x=RayEther.field t x := by
  rw [←RayEther.history]
  apply CounterLift.light
  intro z _ hi
  exact ite_eq_right (show z≠((H+1:Nat):Int) by omega)

private theorem east (H t : Nat) (limit : t≤H) (x : Int) (right : 0≤x) :
    evol (repair H) t x=evol (trial H) t x := by
  by_cases origin : x=0
  · subst x
    exact ((realize (trial H) (fun t=>RayEther.field t 0)).2 t).trans (before H t 0 (by omega)).symm
  induction t generalizing x with
  | zero => exact (realize (trial H) (fun t=>RayEther.field t 0)).1 x (by omega)
  | succ t ih =>
    rw [evol,evol]
    have cmp (y : Int) (valid : 0≤y) : evol (repair H) t y=evol (trial H) t y := by
      by_cases z : y=0
      · subst y
        exact ((realize (trial H) (fun s=>RayEther.field s 0)).2 t).trans (before H t 0 (by omega)).symm
      · exact ih (by omega) y valid z
    rw [cmp (x-1) (by omega),cmp x right,cmp (x+1) (by omega)]

private theorem tip (n t : Nat) (limit : t≤36*n) :
    evol (repair (36*n)) t (((36*n+1:Nat):Int)-t)≠
      RayEther.field t (((36*n+1:Nat):Int)-t) := by
  rw [east _ _ limit _ (by omega),←RayEther.history]
  apply Incoming.open_ray
  intro s _
  rw [RayEther.history]
  apply RayEther.white
  omega

/-- The same nonconstant center clock is realized by two entire genuine
worlds. For all past ticks the eastern fronts differ at the extreme ray
x=1-t and agree throughout the wedge between the center and that ray. -/
theorem control : ∃ V : World, Obeys V ∧ (∀ t:Int,V (t,0)=reference (t,0)) ∧
    ∀ t:Int,t≤0 → (∀ x:Int,0≤x → x<1-t → V (t,x)=reference (t,x)) ∧
      V (t,1-t)≠reference (t,1-t) := by
  let age (n : Nat) (t : Int):=(((36*n:Nat):Int)+t).toNat
  let seq (n : Nat) (q : Int×Int):=evol (repair (36*n)) (age n q.1) q.2
  obtain ⟨V,φ,grows,conv⟩:=CompactSpace.tendsto_subseq seq
  have each (q : Int×Int) : ∀ᶠ n in atTop, seq (φ n) q=V q := by
    have h:=tendsto_pi_nhds.mp conv q
    rw [nhds_discrete] at h
    exact tendsto_pure.mp h
  have patch (E : Finset (Int×Int)) (t : Int) :
      ∃ n,0≤((36*n:Nat):Int)+t ∧ ∀ q∈E,seq n q=V q := by
    obtain ⟨k,old,all_⟩:=((eventually_ge_atTop (-t).toNat).and
      ((eventually_all_finset E).mpr (fun q _=>each q))).exists
    have high : (-t).toNat≤φ k := old.trans (grows.id_le k)
    exact ⟨φ k,by omega,all_⟩
  refine ⟨V,?_,?_,?_⟩
  · intro t x
    obtain ⟨n,old,eq⟩:=patch {(t+1,x),(t,x-1),(t,x),(t,x+1)} t
    rw [←eq (t+1,x) (by simp),←eq (t,x-1) (by simp),←eq (t,x) (by simp),←eq (t,x+1) (by simp)]
    simp only [seq,age,show (((36*n:Nat):Int)+(t+1)).toNat=(((36*n:Nat):Int)+t).toNat+1 by omega,evol]
  · intro t
    obtain ⟨n,old,eq⟩:=patch {(t,0)} t
    rw [←eq (t,0) (by simp)]
    exact ((realize (trial (36*n)) (fun s=>RayEther.field s 0)).2 _).trans (align n t _ old)
  · intro t earlier
    constructor
    · intro x pos inner
      obtain ⟨n,old,eq⟩:=patch {(t,x)} t
      rw [←eq (t,x) (by simp),←align n t x old]
      change evol (repair (36*n)) (age n t) x=_
      rw [east _ _ (by dsimp [age]; omega) x pos]
      exact before _ _ _ (by dsimp [age]; omega)
    · obtain ⟨n,old,eq⟩:=patch {(t,1-t)} t
      rw [←eq (t,1-t) (by simp),←align n t (1-t) old]
      have e:=tip n (age n t) (by dsimp [age]; omega)
      simpa only [seq,age,show ((36*n+1:Nat):Int)-((((36*n:Nat):Int)+t).toNat:Int)=1-t by omega] using e

/-- The ether control exhibits both the incoming eastern discrepancy and
all the simultaneous western first arrivals required of a singleton limit
pair by HistoricFront.geometry. -/
theorem masked : ∃ V : World, Obeys V ∧ (∀ t:Int,reference (t,0)=V (t,0)) ∧
    (∀ t:Int,t<0 → (reference (t,0)||reference (t,1))=(V (t,0)||V (t,1))) ∧
    (reference (0,0)||reference (0,1))≠(V (0,0)||V (0,1)) ∧
    (∀ n : Nat, First reference V (-(n:Int)-1) (-(n:Int))) ∧
    ∀ t:Int,t≤0 → (∀ x:Int,0≤x → x<1-t → V (t,x)=reference (t,x)) ∧
      V (t,1-t)≠reference (t,1-t) := by
  obtain ⟨V,law,center,front⟩:=control
  have same (t : Int) (lt : t<0) :
      (reference (t,0)||reference (t,1))=(V (t,0)||V (t,1)) := by
    rw [center,(front t lt.le).1 1 (by decide) (by omega)]
  have white : reference (0,0)=false := RayEther.white 0 0 (by decide)
  have fork : (reference (0,0)||reference (0,1))≠(V (0,0)||V (0,1)) := by
    rw [center,white,Bool.false_or,Bool.false_or]
    exact Ne.symm (by simpa using (front 0 le_rfl).2)
  have west:=(HistoricFront.geometry dynamics law 0 (fun t=>(center t).symm) same fork).2.2
  exact ⟨V,law,fun t=>(center t).symm,same,fork,by simpa using west,front⟩

end Rule30Submission.EtherFork
