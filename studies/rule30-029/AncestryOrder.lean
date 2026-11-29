import AncestryBudget

namespace Rule30Submission.AncestryOrder
open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30Diagonals
open Rule30Submission.Collision Rule30Submission.CounterLift Rule30Submission.CounterProbe
open Rule30Submission.Ancestry Rule30Submission.AncestryBudget

/-- From a local block of white cells just to the left of a black bit,
    Rule 30 creates the black pair at its left-moving edge regardless of
    every initial bit on its right. -/
theorem front_pair (v : Row) (A : Nat) (positive : 0<A) (u : Int) (black : v u=true)
    (white : ∀ z, u-2*A≤z → z<u → v z=false) :
    evol v A (u-A)=true ∧ evol v A (u-A+1)=true := by
  obtain ⟨n,rfl⟩ : ∃ n, A=n+1 := ⟨A-1,by omega⟩
  have same (s : Nat) (x : Int) (lo : u-2*((n+1:Nat):Int)≤x-s) (hi : x+s≤u) :
      evol v s x=evol (one u) s x := by
    apply light
    intro z l r
    by_cases e : z=u
    · simp [one,e,black]
    · simp [one,e,white z (by omega) (by omega)]
  have edge (s : Nat) (sml : s≤n+1) : evol v s (u-s)=true := by
    rw [same s _ (by omega) (by omega),translate,show u-(s:Int)-u= -(s:Int) by omega,cell_left_edge]
  refine ⟨edge _ le_rfl,?_⟩
  have outside : evol v n (u-n-1)=false := by
    rw [same n _ (by omega) (by omega)]
    exact Collision.outside _ _ _ (Or.inr (by omega))
  rw [show u-((n+1:Nat):Int)+1=u-n by omega,evol,outside,edge n (by omega)]
  rfl

private theorem only_pair (w : Nat) (pos : 1<w) (a b : Bool) (x : Int)
    (h : packet w a b x=true) (g : packet w a b (x+1)=true) :
    x= -(w:Int)-1 ∧ a=true := by
  have support (z : Int) (black : packet w a b z=true) :
      z= -(w:Int)-1 ∨ z= -(w:Int) ∨ z=(w:Int) := by
    by_contra! no
    simp [packet,no.1,no.2.1,no.2.2] at black
  have l := support x h
  have r := support (x+1) g
  have e : x= -(w:Int)-1 := by omega
  refine ⟨e,?_⟩
  rw [show x+1= -(w:Int) by omega] at g
  simpa [packet,show -(w:Int)≠ -(w:Int)-1 by omega] using g

/-- An empty initial left guard pins the western optional bit and the exact
    leftmost ancestor in the bracket. This conclusion uses the nonlinear OR. -/
theorem pin (v : Row) (w A R l : Nat) (a b : Bool) (pos : 1<w) (narrow : w+1≤A)
    (lo : w+1+A≤l) (room : l+A≤R)
    (agree : ∀ x : Int, -(R:Int)≤x → x≤R → evol v A x=packet w a b x)
    (empty : ¬LeftGuard v A l) :
    a=true ∧ v ((A:Int)-(w+1:Nat))=true ∧
      ∀ x : Int, -(l:Int)≤x → x≤(w+1+A:Nat) → v x=true → (A:Int)-(w+1:Nat)≤x := by
  classical
  have sparse := packet_sparse v w A R a b (by omega) (by omega) agree
  obtain ⟨z,zl,zr,bz⟩ := ancestor _ _ _ sparse.1
  let B := (Finset.Icc (-(l:Int)) ((w+1+A:Nat):Int)).filter (fun x => v x=true)
  have nz : B.Nonempty := ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,bz⟩⟩
  let u:=B.min' nz
  have mem : u∈B := Finset.min'_mem _ _
  obtain ⟨iu,bu⟩ := Finset.mem_filter.mp mem
  obtain ⟨ul,ur⟩ := Finset.mem_Icc.mp iu
  have below : ∀ x : Int, -(l:Int)≤x → x≤(w+1+A:Nat) → v x=true → u≤x :=
    fun x l r h => Finset.min'_le B x (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨l,r⟩,h⟩)
  obtain ⟨edge,next⟩ := front_pair v A (by omega) u bu (by
    intro x h q
    cases b : v x
    · rfl
    · exfalso
      by_cases h' : -(l:Int)≤x
      · have := below x h' (by omega) b; omega
      · exact empty ⟨x,by omega,by omega,b⟩)
  rw [agree _ (by omega) (by omega)] at edge
  rw [agree _ (by omega) (by omega)] at next
  obtain ⟨eq,black⟩ := only_pair _ pos _ _ _ edge next
  have : (A:Int)-(w+1:Nat)=u := by omega
  rw [this]
  exact ⟨black,bu,below⟩

/-- Either leaving the western option white or keeping the centered initial
    black bit forces *every* admissible left guard to contain an ancestor. -/
theorem left_density (v : Row) (w A R : Nat) (a b : Bool) (pos : 1<w) (old : w+1<A)
    (keep : a=false ∨ v 0=true)
    (agree : ∀ x : Int, -(R:Int)≤x → x≤R → evol v A x=packet w a b x) :
    ∀ n, w+1+A≤n → n+A≤R → LeftGuard v A n := by
  intro n lo hi
  by_contra empty
  obtain ⟨h,_,min⟩ := pin v w A R n a b pos (by omega) lo hi agree empty
  rcases keep with no|origin
  · simp_all
  · have := min 0 (by omega) (by omega) origin
    omega

/-- The actual 028 padding already suffices at every aligned study width:
    no one-black-cell initial condition, at any translation, gives a control profile. -/
theorem two_ancestors (d : Nat) (hd : 30≤d) (a b : Bool) :
    let w:=d-1; let A:=18+d
    let v:=seed A w a b
    ∃ p q : Int, p≠q ∧ v p=true ∧ v q=true := by
  let w:=d-1
  let A:=18+d
  let R:=4*w+10
  let v:=seed A w a b
  have eq : w+1=d := by dsimp [w]; omega
  have agree (x : Int) (l : -(R:Int)≤x) (r : x≤R) : evol v A x=packet w a b x := by
    have h := restart A w a b 0 x (by dsimp [R] at l; omega) (by dsimp [R] at r; omega)
    exact h
  have s := packet_sparse v w A R a b (by dsimp [w,R]; omega) (by dsimp [w]; omega) agree
  rw [eq] at s
  obtain ⟨f,inj,black⟩ := budget v A d R 1 s (by dsimp [A]; omega) (by dsimp [A,R,w]; omega)
  refine ⟨f 0,f 1,?_,black 0,black 1⟩
  exact fun equal => (by decide : (0:Fin 2)≠1) (inj equal)

-- The corresponding claim about the linear negative control already fails at age two.
theorem rule150_control : run g150 2 (-2)=true ∧ run g150 2 (-1)=false := by decide +kernel

end Rule30Submission.AncestryOrder
