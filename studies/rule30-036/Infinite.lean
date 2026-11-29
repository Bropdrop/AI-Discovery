import EastLanguage
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

namespace Rule30Submission.EastInfinite
open Ruliology.CellularAutomata Rule30Jen Rule30Submission.EastLanguage

def segment (w : Nat→Bool) (n h : Nat) := (List.range' n h).map w

private theorem shorter (w : Nat→Bool) (n a b : Nat) (small : a≤b) (s : Four) :
    Can (segment w n b) s → Can (segment w n a) s := by
  induction a generalizing n b s with
  | zero => simp [segment,Can]
  | succ a ih =>
    obtain ⟨b,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show b≠0 by omega)
    simp only [segment,List.range'_succ,List.map_cons,Can]
    rintro ⟨e,f,on,more⟩
    exact ⟨e,f,on,ih (n+1) b (by omega) _ more⟩

private theorem finite_choice {S : Type} [Fintype S] [Nonempty S] (ok : S→Nat→Prop)
    (down : ∀s a b,a≤b → ok s b → ok s a) (all_ : ∀h,∃s,ok s h) : ∃s,∀h,ok s h := by
  classical
  by_contra! stop
  let deadline (s:S):= (stop s).choose
  obtain ⟨s,pass⟩:=all_ (Finset.univ.sup deadline)
  exact (stop s).choose_spec (down s _ _ (Finset.le_sup (f:=deadline) (Finset.mem_univ s)) pass)

private def Good (w : Nat→Bool) (n : Nat) (s : Four) := ∀h,Can (segment w n h) s
private def after_ (s : Four) (e : Bool×Bool) := tick false e.2 (tick true e.1 s)
private theorem choose_tick (w : Nat→Bool) (n : Nat) (s : Four) (h : Good w n s) :
    ∃ ef : Bool×Bool,(tick true ef.1 s).1=w n ∧ Good w (n+1) (after_ s ef) := by
  let prop (ef : Bool×Bool) (a : Nat):=(tick true ef.1 s).1=w n ∧ Can (segment w (n+1) a) (after_ s ef)
  have down (ef) (a b:Nat) (le:a≤b) (g:prop ef b) : prop ef a :=
    ⟨g.1,shorter w (n+1) a b le _ g.2⟩
  have exists_ (a:Nat) : ∃ ef,prop ef a := by
    have g:=h (a+1)
    simp only [segment,List.range'_succ,List.map_cons,Can] at g
    obtain ⟨e,f,on,more⟩:=g
    exact ⟨(e,f),on,more⟩
  obtain ⟨ef,works⟩:=finite_choice prop down exists_
  exact ⟨ef,(works 0).1,fun a=>(works a).2⟩

/-- A single infinite four-site path, with one coherent right-boundary
stream, realizes a word whenever all of its finite prefixes are admitted. -/
theorem trace (w : Nat→Bool) (finite : ∀ H,∃s,Can (segment w 0 H) s) :
    ∃ row : Nat→Four,∃ e : Nat→Bool,
      (∀ t,row (t+1)=tick (decide (t%2=0)) (e t) (row t)) ∧
      ∀ n,(row (2*n+1)).1=w n := by
  classical
  obtain ⟨s,valid⟩:=finite_choice (fun s h=>Can (segment w 0 h) s) (fun s a b=>fun le=>shorter w 0 a b le s) finite
  let pick (n:Nat) (s : {z : Four // Good w n z}) : Bool×Bool:=(choose_tick w n s.val s.property).choose
  have obey (n:Nat) (s : {z : Four // Good w n z}) :
      (tick true (pick n s).1 s.val).1=w n ∧ Good w (n+1) (after_ s.val (pick n s)) :=
    (choose_tick w n s.val s.property).choose_spec
  let path (n:Nat) : {z : Four // Good w n z}:=Nat.rec (motive:=fun j=>{z : Four // Good w j z})
    ⟨s,valid⟩ (fun j a=>⟨after_ a.val (pick j a),(obey j a).2⟩) n
  let base (n:Nat):Four:=(path n).val
  let drive (n:Nat):=pick n (path n)
  let mid (n:Nat):=tick true (drive n).1 (base n)
  let row (t:Nat) := if t%2=0 then base (t/2) else mid (t/2)
  let e (t:Nat):=if t%2=0 then (drive (t/2)).1 else (drive (t/2)).2
  have even (n:Nat) : row (2*n)=base n ∧ e (2*n)=(drive n).1 := by
    simp only [row,e,ite_eq_left (by omega : (2*n)%2=0),show 2*n/2=n by omega,and_self]
  have odd (n:Nat) : row (2*n+1)=mid n ∧ e (2*n+1)=(drive n).2 := by
    simp [row,e,show (2*n+1)/2=n by omega]
  refine ⟨row,e,?_,fun n=>by rw [(odd n).1];exact (obey n (path n)).1⟩
  intro t
  let n:=t/2
  by_cases parity:t%2=0
  · have id_ : t=2*n := by dsimp [n];omega
    rw [decide_eq_true parity,id_,(odd n).1,(even n).1,(even n).2]
  · have id_ : t=2*n+1 := by dsimp [n];omega
    rw [decide_eq_false parity,id_,show 2*n+1+1=2*(n+1) by omega,(even (n+1)).1,(odd n).1,(odd n).2]
    rfl

private def west (row : Nat→Four) : Nat→Nat→Bool
  | 0,t => (row t).1
  | 1,t => decide (t%2=0)
  | n+2,t => xor (west row (n+1) (t+1)) (west row (n+1) t || west row n t)

private def world (row : Nat→Four) (e : Nat→Bool) (t : Nat) (x : Int) :=
  if x≤1 then west row (1-x).toNat t else if x=2 then (row t).2.1
  else if x=3 then (row t).2.2.1 else if x=4 then (row t).2.2.2 else e t

/-- A genuine forward western half-plane, with actual Rule 30 at every site
through x=4. The unconstrained exterior boundary is x=5. -/
theorem halfplane (w : Nat→Bool) (finite : ∀H,∃s,Can (segment w 0 H) s) :
    ∃ u : Nat→Int→Bool,
      (∀t x,x≤4 → u (t+1) x=rule (u t (x-1)) (u t x) (u t (x+1))) ∧
      (∀t,u t 0=decide (t%2=0)) ∧ ∀n,u (2*n+1) 1=w n := by
  obtain ⟨rows,e,step,hit⟩:=trace w finite
  refine ⟨world rows e,?_,fun _=>rfl,hit⟩
  intro t x in_
  by_cases left_:x≤0
  · let n:=(-x).toNat
    simp only [world,ite_eq_left (by omega : x≤1),ite_eq_left (by omega : x-1≤1),
      ite_eq_left (by omega : x+1≤1),show (1-x).toNat=n+1 by dsimp [n]; omega,
      show (1-(x-1)).toNat=n+2 by dsimp [n]; omega,show (1-(x+1)).toNat=n by dsimp [n]; omega]
    rw [west,rule]
    exact (by decide : ∀ a b : Bool, a=xor (xor a b) b) _ _
  · interval_cases x <;> simp [world,west,step,tick]

/-- Every four-symbol frame has a fixed black marker, two white separators,
and room for one independent binary payload symbol. -/
def frame (v : Nat→Bool) (n : Nat) := if n%4=0 then true else if n%4=2 then v (n/4) else false

private theorem parse_split (s : Mode) (a b : List Bool) : parse s (a++b)=parse (parse s a) b := by
  induction a generalizing s with
  | nil => rfl
  | cons z a ih => exact ih (next s z)

private theorem packet (v : Nat→Bool) (n : Nat) :
    segment (frame v) (4*n) 4=[true,false,v n,false] := by
  simp [segment,List.range'_succ,frame,show (4*n+1+1)%4=2 by omega,
    show (4*n+1+1)/4=n by omega,show (4*n+1+1+1)%4=3 by omega]

theorem admitted (v : Nat→Bool) (h : Nat) : ∃s,Can (segment (frame v) 0 h) s := by
  have all_ (n : Nat) : let st:=parse .start (segment (frame v) 0 (4*n)); st=.start ∨ st=.zero1 ∨ st=.zero3 := by
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      have split : segment (frame v) 0 (4*(n+1))=
          segment (frame v) 0 (4*n) ++ segment (frame v) (4*n) 4 := by
        have eq:=List.range'_append_1 (s:=0) (m:=4*n) (n:=4)
        simp only [Nat.zero_add] at eq
        simp only [segment,←List.map_append,eq,show 4*(n+1)=4*n+4 by omega]
      dsimp only at *
      rw [split,parse_split,packet]
      rcases ih with pre|pre|pre <;> rw [pre] <;> cases v n <;> decide
  obtain ⟨s,ok⟩:=(language _).mpr (show parse .start (segment (frame v) 0 (4*h))≠.dead by
    rcases all_ h with flag|flag|flag <;> rw [flag] <;> decide)
  exact ⟨s,shorter _ 0 h (4*h) (by omega) s ok⟩

def square (n : Nat) := decide (n.sqrt^2=n)
private theorem square_noper : ¬ ∃ T P : Nat,0<P ∧ ∀t≥T,square (t+P)=square t := by
  rintro ⟨T,P,positive,per⟩
  let n:=T+P+1
  have huge : T≤n^2 := by dsimp [n];nlinarith
  have only:=per (n^2) huge
  have on : square (n^2)=true := by simp [square,Nat.sqrt_eq']
  rw [on] at only
  have exact_ : (n^2+P).sqrt^2=n^2+P := by simpa [square] using only
  have lo : n<(n^2+P).sqrt := by
    by_contra! low
    have smaller:=Nat.pow_le_pow_left low 2
    omega
  have cap := Nat.pow_le_pow_left lo 2
  have pn : P≤n := by dsimp [n];omega
  nlinarith

private theorem frame_bit (v : Nat→Bool) (n : Nat) : frame v (4*n+2)=v n := by
  simp only [frame,ite_eq_right (by omega : ¬(4*n+2)%4=0),
    ite_eq_left (by omega : (4*n+2)%4=2),show (4*n+2)/4=n by omega]

/-- Width four does not lock the observable into eventual periodicity. -/
theorem nonlocking : ∃ u : Nat→Int→Bool,
    (∀t x,x≤4 → u (t+1) x=rule (u t (x-1)) (u t x) (u t (x+1))) ∧
    (∀t,u t 0=decide (t%2=0)) ∧ (∀n,u (2*n+1) 1=frame square n) ∧
    ¬∃ T P : Nat,0<P ∧ ∀n≥T,u (2*(n+P)+1) 1=u (2*n+1) 1 := by
  obtain ⟨u,law,clock,word⟩:=halfplane _ (admitted square)
  refine ⟨u,law,clock,word,?_⟩
  rintro ⟨T,P,pos,each⟩
  apply square_noper
  refine ⟨T,P,pos,fun n after_=>?_⟩
  have jump (j : Nat) (late : T≤j) : frame square (j+P)=frame square j := by
    simpa only [word] using each j late
  rw [←frame_bit square (n+P),←frame_bit square n,show 4*(n+P)+2=4*n+2+P+P+P+P by omega]
  rw [jump _ (by omega),jump _ (by omega),jump _ (by omega),jump _ (by omega)]

end Rule30Submission.EastInfinite
