import Admitted

namespace Rule30Submission.SingletonDensity
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission ReservoirCount

/-- All cofinally observed eastern words at one phase of the actual singleton. -/
noncomputable def seen (N P W : Nat) : Finset (Word W) := by
  classical exact Finset.univ.filter (RecurrentComponent.Cofinal (RichReturn.word N P W))

private def pack (h k : Nat) (bits : Nat→Bool) (i : Fin k) : Fin (Admitted.alphabet h) :=
  let v:=BitVec.ofBoolListLE ((List.range (Admitted.length h)).map
    (fun r=>bits (h+i.val*Admitted.length h+r)))
  ⟨v.toNat,by simpa [Admitted.alphabet,v] using v.isLt⟩

private theorem read_pack (h k : Nat) (bits : Nat→Bool) (j : Nat) (room : j<k*Admitted.length h) :
    Admitted.suffix (pack h k bits) j =bits (h+j) := by
  let L:=Admitted.length h
  have lp : 0<L := by simp [L,Admitted.length]
  have large : j/L<k := (Nat.div_lt_iff_lt_mul lp).2 room
  have small := Nat.mod_lt j lp
  have jp : j/L*L+j%L=j := Nat.div_add_mod' ..
  change (if cap : j/L<k then ((pack h k bits ⟨j/L,cap⟩).val.testBit (j%L)) else false)=_
  rw [dite_eq_left large]
  simp only [pack,BitVec.testBit_toNat]
  simp [List.getD_eq_getElem?_getD,List.getElem?_range small,L]
  rw [Nat.add_assoc,jp]

private def pad {W : Nat} (v : Word W) (i : Nat) := if fit : i<W then v ⟨i,fit⟩ else false

private theorem sampled {N P W : Nat} (pos : 0<P) (per : ∀ t≥N,cell (t+P) 0=cell t 0)
    (h : Nat) (v : Word W) (cof : RecurrentComponent.Cofinal (RichReturn.word N P W) v) :
    ∃ f : Int→Bool,
      (∀ t : Fin h,evol f t.val 0=cell (N+h*P-h+t.val) 0) ∧
      ∀ j<W,evol f h ((j+1:Nat):Int)=pad v j := by
  let base := N+h*P-h
  have size:=Nat.le_mul_of_pos_right h pos
  have old : N≤base := by dsimp [base]; omega
  obtain ⟨n,late,read_⟩ := cof h
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le late
  let s:=base+m*P
  have restart (r : Nat) (j : Int) : evol (evol seed s) r j=cell (s+r) j :=
    (CounterLift.shift seed s r j).symm.trans (evol_seed _ _)
  refine ⟨evol seed s,?_,?_⟩
  · intro r
    rw [restart,show s+r.val=base+r.val+m*P by dsimp [s]; omega]
    exact periodic_mul (f:=fun t=>cell t 0) per m (base+r.val) (by omega)
  · intro j hj
    have edge : s+h=N+(h+m)*P := by dsimp [s,base]; rw [Nat.add_mul]; omega
    rw [restart,edge,pad,dite_eq_left hj]
    exact congrFun read_ ⟨j,hj⟩

/-- At every width, including widths between successive block boundaries,
the late singleton reservoir injects into admissible words times the unrestricted remainder. -/
theorem width_bound {N P W : Nat} (pos : 0<P) (per : ∀ t≥N,cell (t+P) 0=cell t 0)
    (h k : Nat) (fits : h+k*Admitted.length h≤W) :
    (seen N P W).card ≤ ((Admitted.alphabet h)^k+(2^h-1)*(Admitted.alphabet h-1)^k)*
      2^(W-(h+k*Admitted.length h)) := by
  classical
  let w0:=h+k*Admitted.length h
  let c (i : Fin h) := cell (N+h*P-h+i.val) 0
  let split (v : Word W) : Word h × Admitted.Blocks h k :=
    (fun i=>pad v i.val,pack h k (pad v))
  let rest (v : Word W) (i : Fin (W-w0)) := pad v (w0+i.val)
  let ok_ := Finset.univ.filter (fun x : Word h × Admitted.Blocks h k=>Admitted.ok h k c x.1 x.2)
  have allowed (v : ↥(seen N P W)) : split v.val ∈ ok_ := by
    obtain ⟨f,clock,read_⟩ := sampled pos per h v.val (Finset.mem_filter.mp v.property).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,f,clock,fun i=>read_ i.val (by omega),?_⟩
    intro j small
    exact (read_ (h+j) (by omega)).trans (read_pack h k _ j small).symm
  let enc (v : ↥(seen N P W)) : ↥ok_ × Word (W-w0) := (⟨split v.val,allowed v⟩,rest v.val)
  have inject : Function.Injective enc := by
    intro v u eq
    have p : split v.val=split u.val := congrArg (fun z : ↥ok_ × Word (W-w0)=>z.1.val) eq
    have tail_ : rest v.val=rest u.val := congrArg Prod.snd eq
    apply Subtype.ext; funext i
    have bit : pad v.val i.val=pad u.val i.val := by
      by_cases near : i.val<h
      · exact congrFun (congrArg Prod.fst p) ⟨i.val,near⟩
      by_cases mid : i.val<w0
      · let j:=i.val-h
        have cap : j<k*Admitted.length h := by dsimp [j,w0] at *; omega
        have e:=congrArg (fun z : Admitted.Blocks h k=>Admitted.suffix z j) (congrArg Prod.snd p)
        change Admitted.suffix (pack h k (pad v.val)) j=Admitted.suffix (pack h k (pad u.val)) j at e
        simpa only [read_pack h k _ j cap,show h+j=i.val by dsimp [j]; omega] using e
      · have j : i.val-w0<W-w0 := by have := i.isLt; omega
        have e:=congrFun tail_ ⟨i.val-w0,j⟩
        simpa only [rest,show w0+(i.val-w0)=i.val by omega] using e
    simpa only [pad,dite_eq_left i.isLt] using bit
  have size := Fintype.card_le_of_injective enc inject
  simp only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at size
  exact size.trans (Nat.mul_le_mul_right _ (Admitted.capacity h k c).2)

/-- For a fixed finite clock and the space of all genuine Rule 30 histories
the normalized exact count converges to the reciprocal of the number of clocks. -/
theorem finite_clock_fraction (h : Nat) (c : Fin h→Bool) :
    Filter.Tendsto (fun k=>(MeasureBound.count (Admitted.ok h k c):ℝ)/
       ((2:ℝ)^h*(Admitted.alphabet h:ℝ)^k)) Filter.atTop (nhds (1/(2:ℝ)^h)) := by
  have aa : 2≤Admitted.alphabet h := Nat.le_of_dvd (by dsimp [Admitted.alphabet]; positivity)
    (by dsimp [Admitted.alphabet,Admitted.length]; exact dvd_pow_self 2 (by omega))
  exact MeasureBound.density h _ aa _ (fun k=>(Admitted.capacity h k c).1)
    (fun k=>(Admitted.capacity h k c).2)

/-- For every proposed period and onset, the proportion of all binary words
in the cofinally occurring eastern language tends to zero as the width grows.
This is a counting measure on words and says nothing about visit frequencies. -/
theorem zero_fraction {N P : Nat} (pos : 0<P) (per : ∀ t≥N,cell (t+P) 0=cell t 0) (Q : Nat) :
    ∃ W0, ∀ W≥W0, Q*(seen N P W).card≤2^W := by
  let h:=2*Q
  let A:=Admitted.alphabet h
  have aa : 2≤A := Nat.le_of_dvd (show 0<A by dsimp [A,Admitted.alphabet]; positivity)
    (by dsimp [A,Admitted.alphabet,Admitted.length]; exact dvd_pow_self 2 (by omega))
  let k:=2*Q*(A-1)
  let W0:=h+k*Admitted.length h
  refine ⟨W0,?_⟩
  intro W large
  let r:=W-W0
  have mem : 2*Q≤2^h := (Nat.lt_two_pow_self (n:=h)).le
  have bound:=width_bound pos per h k large
  have asym:=MeasureBound.small_fraction Q h A k aa mem (by rfl)
  have total : 2^h*A^k=2^W0 := by
    change 2^h*(2^Admitted.length h)^k=2^(h+k*Admitted.length h)
    rw [pow_add,Nat.mul_comm k,←pow_mul]
  calc
    Q*(seen N P W).card ≤ Q*((A^k+(2^h-1)*(A-1)^k)*2^r) := Nat.mul_le_mul_left _ bound
    _ = (Q*(A^k+(2^h-1)*(A-1)^k))*2^r := (Nat.mul_assoc ..).symm
    _ ≤ 2^W0*2^r := Nat.mul_le_mul_right _ (total ▸ asym)
    _ = 2^W := by rw [←pow_add,show W0+r=W by dsimp [r]; omega]

end Rule30Submission.SingletonDensity
