import ControlLock
import BlockGrammar
namespace Rule30Submission.StripCertLock
open Ruliology.CellularAutomata Rule30StripCertificates Rule30RunEnvelopes StripClock

private def eastern (v : Strip.Row 5) : Nat := (ControlLock.pack v).val/4

private theorem packed (x : Strip.Row 5) : ControlLock.unpack (ControlLock.pack x)=x := by
  funext j
  change (BitVec.ofBoolListLE (List.ofFn x)).toNat.testBit j.val=x j
  change (BitVec.ofBoolListLE (List.ofFn x)).getLsbD j.val=x j
  rw [BitVec.getLsbD_ofBoolListLE]
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simp : j.val<(List.ofFn x).length),Option.getD_some,List.getElem_ofFn]

private theorem eastern_step (v : Strip.Row 5) (l r : Bool) :
    eastern (Strip.next v l r)=stripStep 6 (v ⟨1,by decide⟩) r (eastern v) := by
  have table : ∀ a : Fin 256,∀ l r : Bool,eastern (Strip.next (ControlLock.unpack a) l r)=
      stripStep 6 (ControlLock.unpack a ⟨1,by decide⟩) r (eastern (ControlLock.unpack a)) := by decide +kernel
  simpa only [packed] using table (ControlLock.pack v) l r

private theorem eastmask (v : Strip.Row 5) : Strip.mask 5 v=(v ⟨1,by decide⟩ || (eastern v).testBit 0) := by
  have table : ∀ a : Fin 256,Strip.mask 5 (ControlLock.unpack a)=
      (ControlLock.unpack a ⟨1,by decide⟩ || (eastern (ControlLock.unpack a)).testBit 0) := by decide +kernel
  simpa only [packed] using table (ControlLock.pack v)

private theorem advance (row : Nat→Nat) (c : Nat→Bool)
    (bounded : ∀ t,row t<2^6)
    (update : ∀ t,∃z : Bool,row (t+1)=stripStep 6 (c t) z (row t))
    (u : List Bool) (t S : Nat) (start : S.testBit (row t)=true)
    (read_ : ∀j,j<u.length → c (t+j)=u.getD j false) :
    (applyWord 6 u S).testBit (row (t+u.length))=true := by
  induction u generalizing t S with
  | nil => simpa [applyWord] using start
  | cons b u ih =>
    obtain ⟨z,hz⟩:=update t
    have c0 : c t=b := by simpa using read_ 0 (by simp)
    have next : (image 6 b S).testBit (row (t+1))=true := by
      rw [hz,c0];exact mem_imageAux start z _ (bounded _)
    have res:=ih (t+1) (image 6 b S) next (by
      intro j hj
      simpa only [show t+1+j=t+(j+1) by omega,List.getD_cons_succ] using read_ (j+1) (by simp;omega))
    simpa only [applyWord,List.length_cons,show t+(u.length+1)=t+1+u.length by omega] using res

/-- Any official width-six one-warmup strip certificate locks every execution
of the exact eight-cell, two-free-boundary graph, including nonphysical paths. -/
theorem sound (w : List Bool) (pos : 0<w.length) (checked : stripCert w 6 1=true) :
    GraphLock.Lock (edge 5 w) (label 5 w) := by
  intro q legal
  let T:=w.length-(q 0).1.val
  let c (t : Nat):=(q t).2 ⟨1,by decide⟩
  let row (t : Nat):=eastern (q t).2
  have bounded (t : Nat) : row t<2^6 := by
    change (ControlLock.pack (q t).2).val / 4 < 64
    have := (ControlLock.pack (q t).2).isLt
    omega
  have update (t : Nat) : ∃ z : Bool,row (t+1)=stripStep 6 (c t) z (row t) := by
    obtain ⟨_,_,l,r,step⟩:=legal t
    refine ⟨r,?_⟩
    change eastern (q (t+1)).2=_
    rw [step,eastern_step]
  have phase (s : Nat) : (q (T+s)).1.val=s%w.length := by
    rw [ClockRotate.phase (Strip.letter 5) w q (T+s) (fun i _=>legal i) _ (le_refl _)]
    rw [show (q 0).1.val+(T+s)=s+w.length by dsimp [T];have :=(q 0).1.isLt;omega,Nat.add_mod_right]
  have center (s : Nat) : c (T+s)=w.getD (s%w.length) false := by
    have rd:=(legal (T+s)).2.1
    change (q (T+s)).2 ⟨1,by decide⟩=_
    rw [rd,←phase]
    simp [List.getD_eq_getElem?_getD]
  have observation (t : Nat) : label 5 w (q t)=(c t || (row t).testBit 0) := eastmask _
  let S:=applyWord 6 w (fullSet 6)
  change (subsetB 6 (applyWord 6 w S) S && _) = true at checked
  obtain ⟨subset_,out⟩:=Bool.and_eq_true_iff.mp checked
  have whole (n : Nat) (j : Nat) (hj : j<w.length) : c (T+n*w.length+j)=w.getD j false := by
    rw [show T+n*w.length+j=T+(j+n*w.length) by omega,center,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hj]
  have stable (n : Nat) : S.testBit (row (T+(n+1)*w.length))=true := by
    induction n with
    | zero =>
      have full : (fullSet 6).testBit (row T)=true := by rw [fullSet,Nat.testBit_two_pow_sub_one];exact decide_eq_true (bounded _)
      simpa only [S,Nat.zero_add,Nat.one_mul] using advance row c bounded update w T _ full (by simpa using whole 0)
    | succ n ih =>
      have next := advance row c bounded update w _ S ih (whole (n+1))
      have sub:= allBelow_spec subset_ (row (T+(n+1)*w.length+w.length)) (bounded _)
      rw [next] at sub
      simpa only [Nat.succ_mul,Nat.add_assoc,Bool.not_true,Bool.false_or] using sub
  have phase_mask (n j : Nat) (hj : j<w.length) : label 5 w (q (T+(n+1)*w.length+j))=
      (w.getD j false || !colConst 6 (applyWord 6 (w.take j) S) false) := by
    rw [observation,whole _ _ hj]
    have pref:=advance row c bounded update (w.take j) _ S (stable n) (by
      intro i hi
      have lt:i<j:=by simp only [List.length_take] at hi; omega
      rw [whole _ _ (by omega)]
      simp [List.getD_eq_getElem?_getD,lt])
    rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt hj)] at pref
    have forced := List.all_eq_true.mp out j (List.mem_range.mpr hj)
    change (w.getD j false || colConst 6 (applyWord 6 (w.take j) S) false || colConst 6 (applyWord 6 (w.take j) S) true)=true at forced
    cases on : w.getD j false with
    | true => rfl
    | false =>
      rw [on] at forced
      cases color : colConst 6 (applyWord 6 (w.take j) S) false with
      | true =>
        have z := allBelow_spec color (row (T+(n+1)*w.length+j)) (bounded _)
        simpa [pref] using z
      | false =>
        have y : colConst 6 (applyWord 6 (w.take j) S) true=true := by simpa [color] using forced
        have z := allBelow_spec y (row (T+(n+1)*w.length+j)) (bounded _)
        simpa [pref] using z
  refine ⟨T+w.length,w.length,pos,fun t ht=>?_⟩
  let n:=(t-T)/w.length-1
  let j:=(t-T)%w.length
  have lower:1≤(t-T)/w.length := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have jlt:j<w.length:=Nat.mod_lt _ pos
  have written:T+(n+1)*w.length+j=t := by
    have decomp:=Nat.div_add_mod (t-T) w.length
    rw [Nat.mul_comm] at decomp
    rw [show n+1=(t-T)/w.length by dsimp [n];omega]
    dsimp [j];omega
  have nxt:T+(n+1+1)*w.length+j=t+w.length := by rw [Nat.succ_mul];omega
  change label 5 w (q (t+w.length))=label 5 w (q t)
  exact (nxt ▸ phase_mask (n+1) j jlt).trans (written ▸ phase_mask n j jlt).symm

theorem anchored (bs : List Bool) : GraphLock.Lock (edge 5 (BlockGrammar.blocks (true::false::bs)))
    (label 5 (BlockGrammar.blocks (true::false::bs))) :=
  sound _ (by simp [BlockGrammar.blocks,BlockGrammar.block]) (BlockGrammar.certificate bs)

end Rule30Submission.StripCertLock
