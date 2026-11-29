import Gap
import Ruliology.CellularAutomata.Rule30Window

namespace Rule30Submission.ClockFamily
open Ruliology.CellularAutomata Rule30Prize Rule30Window
open Rule30Submission.Origin Rule30Submission.RootGap

/-- The nonconstant covers include every word 1^(P-1)0, P at least 10. -/
theorem single_white (T P : Nat) (hp : 10≤P)
    (measured : ∀ k<P, center (T+k)=decide (k+1<P)) : WhiteRuns T P := by
  have rd (n : Nat) : word T P (T+n)=decide (n%P+1<P) := by
    rw [word,ite_eq_right (by omega),show T+n-T=n by omega,measured _ (Nat.mod_lt _ (by omega))]
  intro r hr pale
  let b := T+P+r
  have white : word T P (b+9)=false := by rwa [show b+9=T+P+9+r by dsimp [b];omega]
  refine ⟨b,0,by dsimp [b];omega,by dsimp [b];omega,?_,?_⟩
  · intro k hk
    let u := P+r+k
    let h := 9-k
    have delta : 0<h ∧ h<P := by dsimp [h];omega
    have w : ¬(u+h)%P+1<P := by
      have old := white
      rw [show b+9=T+(u+h) by dsimp [b,u,h];omega,rd,decide_eq_false_iff_not] at old
      exact old
    rw [show b+k=T+u by dsimp [b,u];omega,rd,decide_eq_true_iff]
    by_contra near
    have uSmall := Nat.mod_lt u (show 0<P by omega)
    have last : u%P=P-1 := by omega
    have folded : (u+h)%P=h-1 := by
      calc (u+h)%P = (u%P+h)%P := (Nat.mod_add_mod ..).symm
           _ = (P+(h-1))%P := by rw [last,show P-1+h=P+(h-1) by omega]
           _ = h-1 := by simp [Nat.mod_eq_of_lt (show h-1<P by omega)]
    exact w (by rw [folded];omega)
  · intro k hk;simpa only [show k=0 by omega,Nat.add_zero] using white

/-- A measured nonconstant clock at this launch whose original black sites
continue through *every* western interval of 3434 depths. -/
theorem actual_ten (K : Nat) :
    ∃ d : Nat, K<d ∧ d≤K+3434 ∧ root 1688 10 (-(d:Int))=true := by
  apply shielded_root 1688 10 (by decide) _ K
  apply single_white _ _ (by decide)
  intro n hn
  rw [center_eq_bit _ (by change _<16384;omega)]
  have wordBits : ∀ i : Fin 10, centerBits.testBit (1688+i.val)=decide (i.val+1<10) := by decide +kernel
  exact wordBits ⟨n,hn⟩

/-- The direct thirteen-tick inverse example lies outside the nine-black
white-run criterion. Its white-black-white triple cannot pass that criterion. -/
theorem thirteen_escapes : ¬ WhiteRuns 1688 13 := by
  have a : word 1688 13 1710=false := by
    change center 1697=false;rw [center_eq_bit _ (by decide)];decide +kernel
  have b : word 1688 13 1711=true := by
    change center 1698=true;rw [center_eq_bit _ (by decide)];decide +kernel
  have c : word 1688 13 1712=false := by
    change center 1699=false;rw [center_eq_bit _ (by decide)];decide +kernel
  intro cover
  obtain ⟨u,j,_,endAt,black,white⟩ := cover 2 (by decide) c
  by_cases first : j=0
  · have on := black 7 (by decide)
    rw [show u+7=1710 by omega] at on
    exact Bool.false_ne_true (a.symm.trans on)
  · have off := white (j-1) (by omega)
    rw [show u+9+(j-1)=1711 by omega] at off
    exact Bool.false_ne_true (off.symm.trans b)

end Rule30Submission.ClockFamily
