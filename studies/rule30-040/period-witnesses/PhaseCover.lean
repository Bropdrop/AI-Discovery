import Ruliology.CellularAutomata.Rule30BlackRuns
import Ruliology.CellularAutomata.Rule30CenterRuns
import Mathlib.Tactic

namespace Rule30Submission.PhaseCover
open Ruliology.CellularAutomata Rule30Jen Rule30Prize Rule30MaskedJen
  Rule30BlackRuns Rule30BlackRuns.SelfShielded

/-- A genuine witness at the requested lag, with a bound on its earlier age. -/
def Hit (T stop P : Nat) : Prop :=
  ∃ t, T ≤ t ∧ t ≤ stop ∧ center (t+P) ≠ center t

/-- The word available at launch from the first P measured center cells. -/
def forecast (T P n : Nat) := center (T + n%P)

/-- In the absence of a witness up to stop, the block actually repeats through stop+P. -/
theorem reads_forecast (T stop P : Nat) (hp : 0<P) (silence : ¬ Hit T stop P) :
    ∀ n, T+n ≤ stop+P → center (T+n) = forecast T P n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h : n<P
    · simp [forecast,Nat.mod_eq_of_lt h]
    · have earlier := ih (n-P) (by omega) (by omega)
      have agree : center ((T+(n-P))+P) = center (T+(n-P)) := by
        by_contra kne
        exact silence ⟨T+(n-P),by omega,by omega,kne⟩
      have nr : (n-P)+P=n := by omega
      have phase : (n-P)%P=n%P := by
        calc (n-P)%P = ((n-P)+P)%P := by simp
             _ = n%P := by rw [nr]
      rw [Nat.add_assoc,nr] at agree
      exact agree.trans (earlier.trans (by simp only [forecast,phase]))

/-- Finite domain of dependence inside a strip. The far boundary is required
only until age W, and the center drive only until the requested observation. -/
private theorem box_cone (a b W h : Nat)
    (drive : ∀ n<h, center (a+n)=center (b+n))
    (init : ∀ x : Nat, 1≤x → x≤W → cell a (x:Int)=cell b (x:Int))
    (wall : ∀ n≤W, cell (a+n) (W:Int)=cell (b+n) (W:Int)) :
    ∀ n≤h, ∀ x : Nat, 1≤x → x≤W → x+n≤2*W →
      cell (a+n) (x:Int) = cell (b+n) (x:Int) := by
  intro n
  induction n with
  | zero => intro hn x hx hw _; simpa using init x hx hw
  | succ n ih =>
    intro hn x hx hw hsum
    by_cases endSite : x=W
    · subst x
      exact wall _ (by omega)
    · have lhs : cell (a+n) ((x:Int)-1)=cell (b+n) ((x:Int)-1) := by
        by_cases first : x=1
        · subst x; exact drive n (by omega)
        · have v := ih (by omega) (x-1) (by omega) (by omega) (by omega)
          rwa [show ((x-1:Nat):Int)=(x:Int)-1 by omega] at v
      have mid := ih (by omega) x hx hw (by omega)
      have rhs := ih (by omega) (x+1) (by omega) (by omega) (by omega)
      change rule (cell (a+n) ((x:Int)-1)) (cell (a+n) (x:Int)) (cell (a+n) ((x:Int)+1)) =
        rule (cell (b+n) ((x:Int)-1)) (cell (b+n) (x:Int)) (cell (b+n) ((x:Int)+1))
      rw [lhs,mid]
      exact congrArg _ rhs

/-- Finite-prefix version of the kit's fourfold shield horizon. -/
theorem shield_at (a b j n : Nat) (h : n<4*j)
    (wa : center a=false) (wb : center b=false)
    (sa : WBAt a 0 j) (sb : WBAt b 0 j)
    (drive : ∀ k<n, center (a+k)=center (b+k)) :
    cell (a+n) 1=cell (b+n) 1 := by
  have init (x : Nat) (lo : 1≤x) (hi : x≤2*j) : cell a (x:Int)=cell b (x:Int) := by
    by_cases even : x%2=0
    · have pos : (x:Int)=0+2*((x/2:Nat):Int) := by omega
      rw [pos,(sa _ (by omega) (by omega)).2,(sb _ (by omega) (by omega)).2]
    · have pos : (x:Int)=0+2*(((x+1)/2:Nat):Int)-1 := by omega
      rw [pos,(sa _ (by omega) (by omega)).1,(sb _ (by omega) (by omega)).1]
  obtain ⟨aw,ae⟩ := wbAt_right_wall j a 0 wa sa
  obtain ⟨bw,be⟩ := wbAt_right_wall j b 0 wb sb
  have wall (k : Nat) (hk : k≤2*j) :
      cell (a+k) ((2*j:Nat):Int)=cell (b+k) ((2*j:Nat):Int) := by
    rw [show ((2*j:Nat):Int)=0+2*(j:Int) by omega]
    by_cases early : k<2*j
    · rw [aw k early,bw k early]
    · rw [show k=2*j by omega,ae,be]
  exact box_cone a b (2*j) n drive init wall n (by omega) 1 (by decide) (by omega) (by omega)

/-- At each white phase of a period beginning H ticks after launch, find a
preceding black run ending at white. Its protected time interval, or the
white run immediately following it, must reach the phase in question. -/
def CoveredFrom (T P H : Nat) : Prop :=
  ∀ r<P, forecast T P (H+r) = false →
    ∃ b j d : Nat, 0<j ∧ b+9*j+d=H+r ∧
      (∀ k<9*j, forecast T P (b+k)=true) ∧ forecast T P (b+9*j)=false ∧
      (d<4*j ∨ ∀ k≤d, forecast T P (b+9*j+k)=false)

/-- A phase cover finds a center-only witness at the specified lag and onset,
allowing different phases to use different black runs. -/
theorem covered_from_hit (T P H : Nat) (hp : 0<P) (cover : CoveredFrom T P H) :
    Hit T (2*T+2*H+P) P := by
  by_contra silent
  let a := T+H
  let b := T+H+P
  have read := reads_forecast T (2*T+2*H+P) P hp silent
  have equal (t : Nat) (lo : T≤t) (hi : t≤2*T+2*H+P) :
      center t = center (t+P) := by
    by_contra h
    exact silent ⟨t,lo,hi,Ne.symm h⟩
  apply window_jen (t₁:=a) (t₂:=b) (by dsimp [a,b];omega)
  · intro s hs
    exact (equal (a+s) (by dsimp [a];omega) (by dsimp [a,b] at *;omega)).trans
      (congrArg center (by dsimp [a,b];omega))
  · intro s hs
    have cen : center (a+s)=center (b+s) :=
      (equal (a+s) (by dsimp [a];omega) (by dsimp [a,b] at *;omega)).trans
        (congrArg center (by dsimp [a,b];omega))
    change (center (a+s) || cell (a+s) 1)=(center (b+s) || cell (b+s) 1)
    cases w : center (a+s) with
    | true => rw [← cen,w];rfl
    | false =>
      rw [← cen,w,Bool.false_or,Bool.false_or]
      let base := P*(s/P)
      have decomp : base+s%P=s := by simpa only [base,Nat.add_comm] using Nat.mod_add_div s P
      have phase (x : Nat) : forecast T P (base+x)=forecast T P x := by
        simp [forecast,base,Nat.add_mod]
      have fc : forecast T P (H+s%P)=false := by
        have v := read (H+s) (by dsimp [b] at hs;omega)
        change center (T+H+s)=false at w
        rw [Nat.add_assoc] at w
        rw [w,show H+s=base+(H+s%P) by omega,phase] at v
        exact v.symm
      obtain ⟨q,j,d,jp,offset,black,white,protection⟩ := cover (s%P) (Nat.mod_lt _ hp) fc
      let t := T+base+q
      have target : t+9*j+d=a+s := by dsimp [t,a];omega
      have later : t+P+9*j+d=b+s := by dsimp [t,b];omega
      have obs (n : Nat) (bound : n≤9*j+d) : center (t+n)=forecast T P (q+n) := by
        have v := read (base+(q+n)) (by dsimp [a,b,t] at *;omega)
        rw [phase] at v
        simpa only [t,Nat.add_assoc] using v
      have same (n : Nat) (bound : n≤9*j+d) : center (t+n)=center (t+P+n) := by
        have v := equal (t+n) (by dsimp [t];omega) (by dsimp [a,b,t] at *;omega)
        simpa only [Nat.add_assoc,Nat.add_comm P n] using v
      have dark (k : Nat) (hk : k<9*j) : center (t+k)=true := (obs _ (by omega)).trans (black _ hk)
      have dark' (k : Nat) (hk : k<9*j) : center (t+P+k)=true :=
        (same _ (by omega)).symm.trans (dark k hk)
      have first : center (t+9*j)=false := (obs _ (by omega)).trans white
      rw [← target,← later]
      rcases protection with bound | whites
      · apply shield_at (t+9*j) (t+P+9*j) j d bound first ((same _ (by omega)).symm.trans first)
          (wbAt_of_black_shield 0 j t dark) (wbAt_of_black_shield 0 j (t+P) dark')
        intro k hk
        simpa only [Nat.add_assoc] using same (9*j+k) (by omega)
      · let trim := 9*j-9
        have tr : trim+9=9*j := by dsimp [trim];omega
        have black9 (k : Nat) (hk : k<9) : center (t+trim+k)=true := by
          simpa only [Nat.add_assoc] using dark (trim+k) (by omega)
        have black9' (k : Nat) (hk : k<9) : center (t+P+trim+k)=true := by
          simpa only [Nat.add_assoc] using dark' (trim+k) (by omega)
        have pale (k : Nat) (hk : k≤d) : center (t+9*j+k)=false := by
          have v := (obs (9*j+k) (by omega)).trans (by simpa only [Nat.add_assoc] using whites k hk)
          simpa only [Nat.add_assoc] using v
        have pale' (k : Nat) (hk : k≤d) : center (t+P+9*j+k)=false := by
          have v := (same (9*j+k) (by omega)).symm.trans (by simpa only [Nat.add_assoc] using pale k hk)
          simpa only [Nat.add_assoc] using v
        have l := (col_in_white_run' 0 d (t+trim) black9 (fun k hk => by
          simpa only [center,Nat.add_assoc t trim 9,tr] using pale k hk)).1
        have r := (col_in_white_run' 0 d (t+P+trim) black9' (fun k hk => by
          simpa only [center,Nat.add_assoc (t+P) trim 9,tr] using pale' k hk)).1
        simpa only [Nat.add_assoc t trim 9,Nat.add_assoc (t+P) trim 9,tr,Int.zero_add] using l.trans r.symm

/-- Allow one complete copy for a shield crossing the end of the block. -/
abbrev Covered (T P : Nat) := CoveredFrom T P P

theorem covered_hit (T P : Nat) (hp : 0<P) (cover : Covered T P) : Hit T (2*T+3*P) P := by
  simpa only [show 2*T+2*P+P=2*T+3*P by omega] using covered_from_hit T P P hp cover

end Rule30Submission.PhaseCover
