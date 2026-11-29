import PhaseCover
import Ruliology.CellularAutomata.Rule30Window

namespace Rule30Submission.LagTransfer
open Ruliology.CellularAutomata Rule30Prize Rule30CenterRuns Rule30Window
open Rule30Submission.PhaseCover

private def Period (f : Nat → Bool) (p : Nat) := ∀ n, f (n+p)=f n

private theorem period_mul {f : Nat → Bool} {p : Nat} (per : Period f p) (k n : Nat) :
    f (n+k*p)=f n := by
  induction k with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul,← Nat.add_assoc,per,ih]

private theorem period_mod {f : Nat → Bool} {p q : Nat} (hp : Period f p) (hq : Period f q) :
    Period f (q%p) := by
  intro n
  have lift := period_mul hp (q/p) (n+q%p)
  have split := Nat.mod_add_div q p
  rw [Nat.mul_comm p (q/p)] at split
  rw [Nat.add_assoc,split] at lift
  exact lift.symm.trans (hq n)

private theorem period_gcd (f : Nat → Bool) (p q : Nat)
    (hp : Period f p) (hq : Period f q) : Period f (Nat.gcd p q) := by
  induction p using Nat.strong_induction_on generalizing q with
  | h p ih =>
    by_cases z : p=0
    · subst p; simpa using hq
    · rw [Nat.gcd_rec]
      exact ih (q%p) (Nat.mod_lt q (by omega)) p (period_mod hp hq) hp

/-- If a center contrast is known at separation gcd(p,q), some observation
must distinguish one of the two proposed lags. Both tests have finite horizons. -/
theorem gcd_hits (s p q : Nat) (hp : 0<p) (hq : 0<q)
    (contrast : center (s+Nat.gcd p q) ≠ center s) :
    Hit s (s+q-1) p ∨ Hit s (s+p-1) q := by
  by_contra h
  push Not at h
  obtain ⟨np,nq⟩ := h
  have read := reads_forecast s (s+q-1) p hp np
  let f := forecast s p
  have fp : Period f p := fun n => by simp [f,forecast]
  have fq : Period f q := by
    intro n
    let r := n%p
    have small : r < p := Nat.mod_lt n hp
    have eq : center (s+r+q)=center (s+r) := by
      by_contra diff
      exact nq ⟨s+r,by omega,by omega,diff⟩
    have fresh := read (r+q) (by omega)
    have value : f (r+q)=center (s+r) := fresh.symm.trans (by simpa only [Nat.add_assoc] using eq)
    have idx : (n+q)%p=(r+q)%p := by simp [r,Nat.add_mod]
    exact (congrArg (fun i => center (s+i)) idx).trans value
  have divisor := period_gcd f p q fp fq 0
  have short : Nat.gcd p q ≤ p := Nat.le_of_dvd hp (Nat.gcd_dvd_left ..)
  have obs := read (Nat.gcd p q) (by omega)
  exact contrast (obs.trans (by simpa only [f,Nat.zero_add,forecast,Nat.zero_mod,Nat.add_zero] using divisor))

/-- Two opposite consecutive center readings in the singleton's doubling window. -/
theorem edge_change (T : Nat) :
    ∃ s, max T 1 ≤ s ∧ s < 2*max T 1 ∧ center (s+1) ≠ center s := by
  let A := max T 1
  have pos : 1≤A := le_max_right ..
  obtain ⟨w,wl,wh,cw⟩ := exists_white A pos
  obtain ⟨b,bl,bh,cb⟩ := exists_black' A pos
  by_contra no
  have uniform (d : Nat) (hd : A+d ≤ 2*A) : center (A+d)=center A := by
    induction d with
    | zero => simp
    | succ n ih =>
      have step : center (A+n+1)=center (A+n) := by
        by_contra diff
        exact no ⟨A+n,by omega,by omega,diff⟩
      exact step.trans (ih (by omega))
  have ww := uniform (w-A) (by omega)
  have bb := uniform (b-A) (by omega)
  rw [show A+(w-A)=w by omega,cw] at ww
  rw [show A+(b-A)=b by omega,cb,←ww] at bb
  contradiction

/-- Every two coprime proposed periods have an explicitly bounded singleton
center disagreement at one of their two lags, for every onset. -/
theorem coprime_onset (T p q : Nat) (hp : 0<p) (hq : 0<q) (cop : Nat.Coprime p q) :
    Hit T (2*(max T 1)+q-2) p ∨ Hit T (2*(max T 1)+p-2) q := by
  obtain ⟨s,lo,hi,chg⟩ := edge_change T
  have lc : T≤s := le_trans (le_max_left ..) lo
  have con : center (s+Nat.gcd p q) ≠ center s := by simpa only [cop.gcd_eq_one] using chg
  rcases gcd_hits s p q hp hq con with ⟨w,l,h,c⟩ | ⟨w,l,h,c⟩
  · exact Or.inl ⟨w,by omega,by omega,c⟩
  · exact Or.inr ⟨w,by omega,by omega,c⟩

/-- A contrast at any positive multiple of the prescribed lag yields a
contrast at that exact lag on the same arithmetic progression. -/
theorem multiple_witness (s P m : Nat) (contrast : center (s+m*P) ≠ center s) :
    ∃ k<m, center ((s+k*P)+P) ≠ center (s+k*P) := by
  by_contra no
  have chain (k : Nat) (hk : k≤m) : center (s+k*P)=center s := by
    induction k with
    | zero => simp
    | succ n ih =>
      have step : center ((s+n*P)+P)=center (s+n*P) := by
        by_contra diff
        exact no ⟨n,by omega,diff⟩
      rw [Nat.succ_mul,← Nat.add_assoc,step,ih (by omega)]
  exact contrast (chain m (by omega))

/-- If all P lags in (L,L+P] have witnesses with earlier ages in [T,B],
the requested lag P has a witness with earlier age in [T,B+L]. -/
theorem gap_witness (T B L P : Nat) (hp : 0<P)
    (gap : ∀ q, L<q → q≤L+P → Hit T B q) : Hit T (B+L) P := by
  let a := L/P
  have divided : L%P+a*P=L := by simpa only [a,Nat.mul_comm (L/P) P] using Nat.mod_add_div L P
  have remainder := Nat.mod_lt L hp
  have bound : a*P≤L := by omega
  obtain ⟨s,lo,hi,diff⟩ := gap ((a+1)*P) (by rw [Nat.succ_mul];omega) (by rw [Nat.succ_mul];omega)
  obtain ⟨k,small,bit⟩ := multiple_witness s P (a+1) diff
  have earlier : k*P≤a*P := Nat.mul_le_mul_right P (by omega)
  exact ⟨s+k*P,by omega,by omega,bit⟩

/-- One original contrast tests translated pairs of proposed lags at only two
earlier ages. No bound is imposed on the proposed lags. -/
theorem translated (s h p : Nat) (contrast : center (s+h) ≠ center s) :
    center ((s+h)+p) ≠ center (s+h) ∨ center (s+(p+h)) ≠ center s := by
  by_cases v : center ((s+h)+p) = center (s+h)
  · right
    rwa [show s+(p+h)=(s+h)+p by omega,v]
  · exact Or.inl v

/-- Recover the actual small-lag witnesses already in the official 16384-tick
certificate, keeping the precise 32 allowed earlier ages. -/
theorem official_contrast (h : Nat) (pos : 0<h) (small : h≤4096) :
    ∃ k<32, center (8192+k+h) ≠ center (8192+k) := by
  have witnesses := List.all_eq_true.1 witnessCheck_true (h-1)
    (List.mem_range.2 (show h-1 < windowN/4 by change h-1<4096;omega))
  obtain ⟨k, inRange, contrast⟩ := List.any_eq_true.1 witnesses
  have hk := List.mem_range.1 inRange
  change (centerBits.testBit (8192+k) != centerBits.testBit (8192+k+(h-1+1)))=true at contrast
  rw [show h-1+1=h by omega] at contrast
  refine ⟨k,hk,?_⟩
  rw [center_eq_bit _ (by change _<16384;omega),center_eq_bit _ (by change _<16384;omega)]
  exact Ne.symm (bne_iff_ne.mp contrast)

/-- Any 4097 consecutive candidate lags, anywhere among the naturals, have at
most one without a genuine center mismatch at an earlier age in [8192,12319].
This uses no larger cellular computation than the official witness table. -/
theorem distant_pair (p q : Nat) (order : p<q) (gap : q≤p+4096) :
    Hit 8192 12319 p ∨ Hit 8192 12319 q := by
  obtain ⟨k,hk,obs⟩ := official_contrast (q-p) (by omega) (by omega)
  rcases translated (8192+k) (q-p) p obs with left | right
  · exact Or.inl ⟨8192+k+(q-p),by omega,by omega,left⟩
  · refine Or.inr ⟨8192+k,by omega,by omega,?_⟩
    rwa [show p+(q-p)=q by omega] at right

end Rule30Submission.LagTransfer
