import ShortFold
import Fringe

namespace Rule30Submission.FringeFold
open Ruliology.CellularAutomata Rule30Diagonals
open Rule30Submission.MovingPoly Rule30Submission.EastFold Rule30Submission.FoldPeriod
open scoped BigOperators

private def charge (k s : Nat) : F := if k=2*s+17 ∧ s%2=0 then 1 else 0

private theorem second_white (t : Nat) : D 2 (t+2)=false := by
  rw [show t+2=t+1+1 by omega,D_step 0,D_zero,D_one]
  rfl

private theorem folded (k s : Nat) : eastern (19+k) (18+s) =
    if k≤17+2*s then D (17+2*s-k) (18+s) && D (17+2*s-k+1) (18+s) else false := by
  simpa using fold k s 0 (dvd_zero _)

private theorem term_law
    (fringe : ∀ k s : Nat, k=2*s+17 → (kernel (k+32)).coeff (s+16)=
      (kernel k).coeff s+(if s%2=0 then 1 else 0))
    (k s : Nat) (large : 528≤k) :
    term (k+32) (s+16)=term k s+charge k s := by
  by_cases cap : 2*s≤k
  · have word := WestShort.early_mul 2 k s cap large
    norm_num only [Nat.reduceMul] at word
    by_cases eqn : k=2*s+17
    · have live : eastern (19+k) (18+s)=true := by
        rw [folded,ite_eq_left (by omega),show 17+2*s-k=0 by omega,D_zero,
          show 18+s=(17+s)+1 by omega,D_one]
        rfl
      simp only [term,word,live,ite_true,mul_one,fringe _ _ eqn]
      simp [charge,eqn]
    · by_cases inr : k<2*s+16
      · have co := High.high_coeff 4 k s (by norm_num; omega)
        norm_num only [Nat.reducePow,Nat.reduceMul] at co
        simp [term,word,co,charge,eqn]
      · have no : eastern (19+k) (18+s)=false := by
          rw [folded]; split
          · have eq1 : 17+2*s-k=1 := by omega
            rw [eq1,show 18+s=(16+s)+2 by omega,second_white]
            simp
          · rfl
        simp [term,word,no,charge,eqn]
  · simp [term,High.coeff_zero k s (by omega),High.coeff_zero (k+32) (s+16) (by omega),
      charge,show k≠2*s+17 by omega]

private theorem sum_charge (k : Nat) (large : 528≤k) :
    ∑ s ∈ Finset.range (k+1), charge k s = if k%4=1 then 1 else 0 := by
  by_cases phase : k%4=1
  · have form (s : Nat) : charge k s=if s=(k-17)/2 then 1 else 0 := by
      unfold charge; split_ifs <;> first | rfl | omega
    simp [form,phase,show (k-17)/2<k+1 by omega]
  · have form (s : Nat) : charge k s=0 := by
      simp [charge,show ¬(k=2*s+17 ∧ s%2=0) by omega]
    simp [form,phase]

private theorem total_law
    (fringe : ∀ k s : Nat, k=2*s+17 → (kernel (k+32)).coeff (s+16)=
      (kernel k).coeff s+(if s%2=0 then 1 else 0))
    (k : Nat) (large : 528≤k) : total (k+32)=total k+(if k%4=1 then 1 else 0) := by
  unfold total
  rw [show k+32+1=16+(k+1+16) by omega,Finset.sum_range_add]
  have dead (s : Nat) (hs : s<16) : term (k+32) s=0 := by
    rw [term,folded,ite_eq_right (by omega : ¬k+32≤17+2*s)]; simp
  rw [show ∑ s ∈ Finset.range 16, term (k+32) s=0 from
    Finset.sum_eq_zero (fun s hs => dead s (Finset.mem_range.mp hs)),zero_add]
  simp only [show ∀ s, term (k+32) (16+s)=term k s+charge k s from
    fun s => (congrArg (term (k+32)) (Nat.add_comm 16 s)).trans (term_law fringe k s large)]
  rw [Finset.sum_range_add]
  have no : ∑ s ∈ Finset.range 16,(term k (k+1+s)+charge k (k+1+s))=0 := by
    apply Finset.sum_eq_zero
    intro s _; simp [term,High.coeff_zero k (k+1+s) (by omega),charge,show k≠2*(k+1+s)+17 by omega]
  rw [no,add_zero,Finset.sum_add_distrib,sum_charge k large]

private theorem block_law
    (fringe : ∀ k s : Nat, k=2*s+17 → (kernel (k+32)).coeff (s+16)=
      (kernel k).coeff s+(if s%2=0 then 1 else 0))
    (k : Nat) (large : 528≤k) : ∑ s ∈ Finset.range 64,total (k+s)=0 := by
  rw [show (64:Nat)=32+32 by decide,Finset.sum_range_add]
  simp only [show ∀ s, total (k+(32+s)) = total (k+s) + (if (k+s)%4=1 then 1 else 0) from
    fun s => by rw [show k+(32+s)=k+s+32 by omega,total_law fringe _ (by omega)]]
  rw [Finset.sum_add_distrib,←add_assoc,CharTwo.add_self_eq_zero,zero_add]
  rw [show (32:Nat)=16+16 by decide,Finset.sum_range_add]
  simp only [show ∀ s, (k+(16+s))%4=(k+s)%4 from by intro s; omega,CharTwo.add_self_eq_zero]

theorem corrected_shift (k : Nat) (large : 528≤k) :
    total (k+32)=total k+(if k%4=1 then 1 else 0) := total_law Fringe.shift k large

theorem aligned_block_zero (k d : Nat) (large : 528≤k) (phase : 2^(19+k+63)∣d) :
    ∑ j ∈ Finset.range 64,
      MovingEval.bit (action (k+j) (eastern (19+(k+j))) (d+18))=0 := by
  calc
    _ = ∑ j ∈ Finset.range 64, total (k+j) := by
      apply Finset.sum_congr rfl
      intro j hj
      apply aligned_total
      exact dvd_trans (Nat.pow_dvd_pow 2 (by have := Finset.mem_range.mp hj; omega)) phase
    _ = 0 := block_law Fringe.shift k large

theorem no_half_period (T : Nat) : ∃ k≥T, total (k+32)≠total k := by
  let k := 4*(T+528)+1
  refine ⟨k,by dsimp [k]; omega,?_⟩
  rw [corrected_shift k (by dsimp [k]; omega),ite_eq_left (by dsimp [k]; omega : k%4=1)]
  exact fun h => one_ne_zero (add_left_cancel (show total k+1=total k+0 by simpa only [add_zero] using h))

private theorem iterate (p t T : Nat) (h : ∀ j≥T,total (j+p)=total j) (ht : T≤t) (m : Nat) :
    total (t+p*m)=total t := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ,←Nat.add_assoc,h _ (by omega),ih]

theorem period_multiple (p T : Nat) (per : ∀ j≥T,total (j+p)=total j) : 64∣p := by
  by_contra bad
  have cls : ∀ a : Fin 64, a.val≠0 → ∃ n : Fin 6, (a.val*2^n.val)%64=32 := by decide +kernel
  have nz : p%64≠0 := by simpa only [Nat.dvd_iff_mod_eq_zero] using bad
  obtain ⟨n,hn⟩ := cls ⟨p%64,Nat.mod_lt _ (by decide)⟩ nz
  let d := p*2^n.val
  have residue : d%64=32 := by
    change (p*2^n.val)%64=32
    simpa [Nat.mul_mod] using hn
  obtain ⟨k,hk,mismatch⟩ := no_half_period (max T 528)
  have known := iterate 64 (k+32) 528 (fun j hj => ShortFold.depth_period _ hj)
    (by omega) (d/64)
  have supposed := iterate p k T per (by omega) (2^n.val)
  change total (k+d)=_ at supposed
  rw [show k+d=k+32+64*(d/64) by omega,known] at supposed
  exact mismatch supposed

end Rule30Submission.FringeFold
