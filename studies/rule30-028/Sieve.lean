import R027
import Mathlib.Algebra.Polynomial.Expand

namespace Rule30Submission.Sieve
open Polynomial Rule30Submission.MovingEval Rule30Submission.Scale

abbrev F := ZMod 2
noncomputable def fib : Nat → F[X]
  | 0 => 0
  | n+1 => NestCoeff.kernel n

private theorem doubling (j : Nat) : fib (2*j)=(1+X)*(fib j)^2 ∧
    fib (2*j+1)=(fib (j+1))^2+(fib j)^2 := by
  cases j with
  | zero => simp [fib,NestCoeff.kernel]
  | succ j =>
    simp only [show 2*(j+1)=(2*j+1)+1 by omega,fib]
    exact NestCoeff.doubling j

private theorem sq_expand (p : F[X]) : p^2=expand F 2 p := by
  rw [←map_frobenius_expand]
  have eqn : frobenius F 2=RingHom.id F := by
    ext z
    change z^2=z
    exact ZMod.pow_card z
  rw [eqn,map_id]

private theorem even_sq (p : F[X]) (s : Nat) : (p^2).coeff (2*s)=p.coeff s := by
  rw [sq_expand,coeff_expand_mul' (by decide : 0<2)]

private theorem odd_sq (p : F[X]) (s : Nat) : (p^2).coeff (2*s+1)=0 := by
  simp [sq_expand,coeff_expand (by decide : 0<2),show ¬2∣2*s+1 by omega]

private theorem weighted_even (p : F[X]) (s : Nat) :
    ((1+X)*p^2).coeff (2*s)=p.coeff s := by
  cases s with
  | zero => simpa [add_mul] using even_sq p 0
  | succ s =>
    rw [add_mul,one_mul,coeff_add,show 2*(s+1)=(2*s+1)+1 by omega,coeff_X_mul,odd_sq,
      show 2*s+1+1=2*(s+1) by omega,even_sq,add_zero]

private theorem weighted_odd (p : F[X]) (s : Nat) :
    ((1+X)*p^2).coeff (2*s+1)=p.coeff s := by
  rw [add_mul,one_mul,coeff_add,coeff_X_mul,odd_sq,even_sq,zero_add]

abbrev State := F × F
abbrev Site := Nat × Nat
noncomputable def state (i : Site) : State := ((fib i.1).coeff i.2,(fib (i.1+1)).coeff i.2)

inductive Digit where | ee | eo | oe | oo deriving DecidableEq

def child : Digit → Site → Site
  | .ee,(n,s) => (2*n,2*s)
  | .eo,(n,s) => (2*n,2*s+1)
  | .oe,(n,s) => (2*n+1,2*s)
  | .oo,(n,s) => (2*n+1,2*s+1)

def step : Digit → State → State
  | .ee,(a,b) => (a,a+b)
  | .eo,(a,_) => (a,0)
  | .oe,(a,b) => (a+b,b)
  | .oo,(_,b) => (0,b)

/-- Both coefficient bits close under all four dyadic refinements. -/
theorem refine (d : Digit) (i : Site) : state (child d i)=step d (state i) := by
  obtain ⟨n,s⟩:=i
  cases d <;> simp only [state,child,step,show 2*n+1+1=2*(n+1) by omega,
    (doubling (n+1)).1,(doubling n).1,(doubling n).2,coeff_add,weighted_even,weighted_odd,even_sq,odd_sq,
    add_zero] <;> congr 1 <;> apply add_comm

def locate : List Digit → Site → Site
  | [],i => i
  | d::ds,i => locate ds (child d i)

def follow : List Digit → State → State
  | [],z => z
  | d::ds,z => follow ds (step d z)

theorem exact_path (ds : List Digit) (i : Site) :
    state (locate ds i)=follow ds (state i) := by
  induction ds generalizing i with
  | nil => rfl
  | cons d ds ih => rw [locate,follow,ih,refine]

theorem quiet_path (ds : List Digit) (i : Site) (h : state i=(0,0)) :
    state (locate ds i)=(0,0) := by
  rw [exact_path,h]
  induction ds with
  | nil => rfl
  | cons d ds ih => cases d <;> simpa [follow,step] using ih

private theorem append_digit (ds : List Digit) (d : Digit) (z : Site) : locate (ds++[d]) z=child d (locate ds z) := by
  induction ds generalizing z with
  | nil => rfl
  | cons b bs ih => exact ih (child b z)

/-- Rank a path by its length. Unique binary coordinates ensure that quadrants
    are disjoint and together cover the entire descendant square. -/
theorem covers (r n s : Nat) : ∃ ds : List Digit, ds.length=r ∧
    locate ds (n/2^r,s/2^r)=(n,s) := by
  induction r generalizing n s with
  | zero => exact ⟨[],rfl,by simp [locate]⟩
  | succ r ih =>
    obtain ⟨ds,len,h⟩:=ih (n/2) (s/2)
    let d : Digit := if n%2=0 then (if s%2=0 then .ee else .eo)
                     else (if s%2=0 then .oe else .oo)
    refine ⟨ds++[d],by simp [len],?_⟩
    rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,show 2*2^r=2^(r+1) by rw [Nat.pow_succ,Nat.mul_comm]] at h
    rw [append_digit,h]
    dsimp [d]
    split <;> split <;> simp only [child,Prod.mk.injEq] <;> omega

/-- Count surviving descendant leaves, bounding even those with only the
    second coefficient live. -/
def live : Nat → State → Nat
  | 0,z => if z=(0,0) then 0 else 1
  | r+1,z => live r (step .ee z)+live r (step .eo z)+live r (step .oe z)+live r (step .oo z)

private theorem zero_live (r : Nat) : live r (0,0)=0 := by
  induction r with
  | zero => rfl
  | succ r ih => simp [live,step,ih]

private theorem compose_bound (r h k : Nat)
    (bound : ∀ z,live r z≤k) (z : State) :
    live (r+h) z≤live h z*k := by
  induction h generalizing z with
  | zero =>
    by_cases ez : z=(0,0)
    · simp [ez,zero_live]
    · simpa [live,ez] using bound z
  | succ h ih =>
    simp only [live,Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (ih _) (ih _)) (ih _)) (ih _)

theorem thinning (r : Nat) (z : State) : live (2*r) z≤12^r := by
  induction r generalizing z with
  | zero =>
    by_cases h : z=(0,0) <;> simp [live,h]
  | succ r ih =>
    have b : ∀ v : State, live 2 v≤12 := by decide
    rw [show 2*(r+1)=2*r+2 by omega,Nat.pow_succ,Nat.mul_comm (12^r)]
    exact (compose_bound (2*r) 2 (12^r) ih z).trans (Nat.mul_le_mul_right _ (b z))

-- This entire square is discarded at once; the width and its singleton row
-- are fixed throughout the descent.
theorem quiet_square (r n s : Nat) (dead : state (n/2^r,s/2^r)=(0,0)) :
    state (n,s)=(0,0) := by
  obtain ⟨ds,_,eqn⟩:=covers r n s
  rw [←eqn]
  exact quiet_path ds _ dead

private theorem diagonal (n : Nat) : state (n,n)=(0,1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases z : n=0
    · subst n; simp [state,fib,NestCoeff.kernel]
    have h := ih (n/2) (by omega)
    by_cases e : n%2=0
    · have c := refine .ee (n/2,n/2)
      simp only [child,show 2*(n/2)=n by omega,h,step,zero_add] at c
      exact c
    · have c := refine .oo (n/2,n/2)
      simp only [child,show 2*(n/2)+1=n by omega,h,step] at c
      exact c

theorem last_weight (n : Nat) : (state (n+1,n)).1=1 := congrArg Prod.snd (diagonal n)

-- Live positions as an actual finite set, so the bound counts source coordinates.
noncomputable def leaves : Nat → Site → Finset Site
  | 0,i => if state i=(0,0) then ∅ else {i}
  | r+1,i =>
      leaves r (child .ee i) ∪ leaves r (child .eo i) ∪
        leaves r (child .oe i) ∪ leaves r (child .oo i)

private theorem path_mem (ds : List Digit) (i : Site)
    (nz : state (locate ds i)≠(0,0)) : locate ds i∈leaves ds.length i := by
  induction ds generalizing i with
  | nil => change state i≠(0,0) at nz; simp [leaves,locate,nz]
  | cons d ds ih =>
    have m:=ih (child d i) nz
    simp only [locate,List.length_cons,leaves,Finset.mem_union]
    cases d <;> tauto

private theorem card_le (r : Nat) (i : Site) : (leaves r i).card ≤ live r (state i) := by
  induction r generalizing i with
  | zero => by_cases z : state i=(0,0) <;> simp [leaves,live,z]
  | succ r ih =>
    have union (a b c d : Finset Site) : (a∪b∪c∪d).card≤a.card+b.card+c.card+d.card := by
      have u:=Finset.card_union_le a b
      have v:=Finset.card_union_le (a∪b) c
      have w:=Finset.card_union_le (a∪b∪c) d
      omega
    simp only [leaves,live,←refine]
    exact (union _ _ _ _).trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (ih _) (ih _)) (ih _)) (ih _))

noncomputable def liveTile (p a b : Nat) : Finset Site :=
  ((Finset.Ico (a*p) ((a+1)*p)) ×ˢ (Finset.Ico (b*p) ((b+1)*p))).filter (fun i => state i≠(0,0))

theorem tile_bound (r a b : Nat) : (liveTile (2^(2*r)) a b).card ≤ 12^r := by
  apply (Finset.card_le_card (t := leaves (2*r) (a,b)) ?_).trans ((card_le _ _).trans (thinning _ _))
  intro i mem
  obtain ⟨n,s⟩:=i
  simp only [liveTile,Finset.mem_filter,Finset.mem_product,Finset.mem_Ico] at mem
  have p := Nat.two_pow_pos (2*r)
  have div (j h : Nat) (lo : h*2^(2*r)≤j) (hi : j<(h+1)*2^(2*r)) : j/2^(2*r)=h := by
    have l := (Nat.le_div_iff_mul_le p).mpr lo
    have u := (Nat.div_lt_iff_lt_mul p).mpr hi
    omega
  obtain ⟨ds,len,hit⟩:=covers (2*r) n s
  rw [div n a mem.1.1.1 mem.1.1.2,div s b mem.1.2.1 mem.1.2.2] at hit
  have nz : state (locate ds (a,b))≠(0,0) := hit.symm ▸ mem.2
  simpa only [len,hit] using path_mem ds (a,b) nz

theorem impulse (w A s : Nat) (y : Int) (inside : y.natAbs<w) :
    bit (response (NestSlice.pulse (A+s) y) w A 0)=(state (w-y.natAbs,s)).1 := by
  have h:=NestSlice.kernel_read (A+s) y (w-y.natAbs-1) A
  rw [show y.natAbs+1+(w-y.natAbs-1)=w by omega] at h
  rw [show w-y.natAbs=(w-y.natAbs-1)+1 by omega]
  simpa [NestSlice.series,state,fib] using h

end Rule30Submission.Sieve
