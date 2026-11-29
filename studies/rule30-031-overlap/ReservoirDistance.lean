import R031

namespace Rule30Submission.ReservoirDistance
open Ruliology.CellularAutomata Rule30Jen Rule30MaskedJen
open Rule30Submission.ObserverWindow

/-- The finite version of the strip propagation in Jen's separated-column
    theorem. The two boundary histories are only needed through horizon H. -/
private theorem finite_strip {j k : Int} {a b H : Nat}
    (eqn : strip j k a=strip j k b)
    (ends : ∀ s≤H,cell (a+s) j=cell (b+s) j ∧ cell (a+s) k=cell (b+s) k) :
    ∀ s≤H,∀ x : Int,j≤x → x≤k → cell (a+s) x=cell (b+s) x := by
  intro s
  induction s with
  | zero =>
    intro hs x lo hi
    by_cases w : x=j
    · subst x; exact (ends 0 hs).1
    by_cases e : x=k
    · subst x; exact (ends 0 hs).2
    have entry:=congrArg (fun l=>l.getD (x-j-1).toNat false) eqn
    simp only [strip,List.getD_eq_getElem?_getD,List.getElem?_map,
      List.getElem?_range (show (x-j-1).toNat<(k-j-1).toNat by omega),Option.map_some,Option.getD_some] at entry
    simpa only [Nat.add_zero,show j+1+(((x-j-1).toNat:Nat):Int)=x by omega] using entry
  | succ s ih =>
    intro hs x lo hi
    by_cases w : x=j
    · subst x; exact (ends _ hs).1
    by_cases e : x=k
    · subst x; exact (ends _ hs).2
    change rule (cell (a+s) (x-1)) (cell (a+s) x) (cell (a+s) (x+1))=
      rule (cell (b+s) (x-1)) (cell (b+s) x) (cell (b+s) (x+1))
    rw [ih (by omega) (x-1) (by omega) (by omega),ih (by omega) x lo hi,
      ih (by omega) (x+1) (by omega) (by omega)]

private theorem extend {f : Nat→Bool} {n P U : Nat} (per : repeats f n P U)
    (a j : Nat) (start : n≤a) (finish : a+j*P≤U) : f (a+j*P)=f a := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul,←Nat.add_assoc] at finish ⊢
    rw [per _ (by omega) finish,ih (by omega)]

/-- n at the start and the gap's 2^w states are the only parameters of the
    deadline. Agreement is tested only for comparisons entirely inside it. -/
def limit (n P : Nat) (x : Int) := 2*(n+2^(x.natAbs-1)*P)

theorem two_sites (n P : Nat) (pos : 0<P) (x : Int) (off : x≠0) :
    ¬(repeats (fun t=>cell t 0) n P (limit n P x) ∧
      repeats (fun t=>cell t x) n P (limit n P x)) := by
  rintro ⟨ctr,outer⟩
  let j := min 0 x
  let k := max 0 x
  let y : Int := if x<0 then -1 else 0
  have width : (k-j-1).toNat=x.natAbs-1 := by
    rcases lt_or_gt_of_ne off with neg|posx
    · simp only [j,k,min_eq_right (by omega : x≤0),max_eq_left (by omega : x≤0)]; omega
    · simp only [j,k,min_eq_left (by omega : 0≤x),max_eq_right (by omega : 0≤x)]; omega
  have bounds : j≤y ∧ y+1≤k ∧ -1≤y ∧ y≤0 := by
    rcases lt_or_gt_of_ne off with neg|posx
    · simp only [j,k,y,ite_eq_left neg,min_eq_right (by omega : x≤0),max_eq_left (by omega : x≤0)]; omega
    · simp only [j,k,y,ite_eq_right (by omega : ¬x<0),min_eq_left (by omega : 0≤x),max_eq_right (by omega : 0≤x)]; omega
  obtain ⟨u,v,lt,bound_,eqn⟩:=pigeonhole (k-j-1).toNat (fun i=>strip j k (n+i*P))
    (fun _=>by simp only [strip,List.length_map,List.length_range])
  rw [width] at bound_
  let A:=n+u*P
  let B:=n+v*P
  have strict : A<B := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right lt pos) _
  have bound : 2*B≤limit n P x := by
    have e:=Nat.mul_le_mul_right P bound_; dsimp [B,limit]; omega
  have shift (s : Nat) : A+s+(v-u)*P=B+s := by
    dsimp [A,B]; rw [Nat.sub_mul]; have e:=Nat.mul_le_mul_right P (show u≤v by omega); omega
  have align {f : Nat→Bool} (rep : repeats f n P (limit n P x)) (s : Nat) (hs : s≤B) :
      f (A+s)=f (B+s) := by
    rw [←shift s]
    exact (extend rep (A+s) (v-u) (by dsimp [A]; omega) (by rw [shift]; omega)).symm
  have ends (s : Nat) (hs : s≤B) :
      cell (A+s) j=cell (B+s) j ∧ cell (A+s) k=cell (B+s) k := by
    have c:=align ctr s hs
    have e:=align outer s hs
    rcases lt_or_gt_of_ne off with neg|posx
    · simpa only [j,k,min_eq_right (by omega : x≤0),max_eq_left (by omega : x≤0)] using And.intro e c
    · simpa only [j,k,min_eq_left (by omega : 0≤x),max_eq_right (by omega : 0≤x)] using And.intro c e
  have interior:=finite_strip eqn ends
  let m:=((B:Int)+y).toNat
  have edge : y-(m:Int)= -(B:Int) := by dsimp [m]; omega
  have length_ : m≤B := by dsimp [m]; omega
  apply window_jen_col m strict edge
  · intro s hs
    exact interior s (by omega) y bounds.1 (by omega)
  · intro s hs
    rw [orCol,orCol,interior s (by omega) y bounds.1 (by omega),
      interior s (by omega) (y+1) (by omega) bounds.2.1]

/-- On a [n,3n] slab the guaranteed defects reach all sites in a band whose
    radius grows logarithmically with n/P. Their times need not coincide. -/
theorem band (T P : Nat) (pos : 0<P) (center : ∀t≥T,cell (t+P) 0=cell t 0)
    (n D : Nat) (late_ : T≤n) (spread : 2*(2^(D-1)*P)≤n) :
    ∀ x : Int,x≠0 → x.natAbs≤D → ∃ t≥n,t+P≤3*n ∧ cell (t+P) x≠cell t x := by
  intro x off dist
  by_contra! silent
  have width : 2^(x.natAbs-1)≤2^(D-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hp:=Nat.mul_le_mul_right P width
  have end_ : limit n P x≤3*n := by dsimp [limit]; omega
  exact two_sites n P pos x off ⟨fun t ht _=>center t (by omega),
    fun t ht h=>silent t ht (by omega)⟩

/-- This also breaks a spatial copy of the center, in any prescribed temporal
    phase. The mismatching endpoint may be the second tick of the lag pair. -/
theorem phase_slip (T P : Nat) (pos : 0<P) (center : ∀t≥T,cell (t+P) 0=cell t 0)
    (n D : Nat) (late_ : T≤n) (spread : 2*(2^(D-1)*P)≤n)
    (x : Int) (off : x≠0) (dist : x.natAbs≤D) (phase : Nat) :
    ∃ t≥n,t≤3*n ∧ cell t x≠cell (t+phase) 0 := by
  obtain ⟨t,start,finish,defect⟩:=band T P pos center n D late_ spread x off dist
  by_cases e : cell t x=cell (t+phase) 0
  · refine ⟨t+P,by omega,finish,?_⟩
    rw [show t+P+phase=t+phase+P by omega,center _ (by omega),←e]
    exact defect
  · exact ⟨t,start,by omega,e⟩

end Rule30Submission.ReservoirDistance
