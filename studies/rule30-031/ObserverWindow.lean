import Observer
import Ruliology.CellularAutomata.Rule30MaskedJen

namespace Rule30Submission.ObserverWindow
open Ruliology.CellularAutomata Rule30Jen Rule30MaskedJen
open Rule30Submission.Observer Rule30Submission.SourceMemory

/-- Equality for one period, only for comparisons completely inside the window. -/
def repeats (f : Nat→Bool) (T P U : Nat) := ∀ t≥T, t+P≤U → f (t+P)=f t

private theorem multiple {f : Nat→Bool} {T P U : Nat} (per : repeats f T P U)
    (a n : Nat) (early : T≤a) (late : a+n*P≤U) : f (a+n*P)=f a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,←Nat.add_assoc] at late ⊢
    rw [per _ (by omega) late,ih (by omega)]

private theorem deadline (T P : Nat) (pos : 0<P) (f : Nat→Bool)
    (update : Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool)
    (rec : ∀t,cell (t+2) (-1)=update (cell t (-1)) (cell (t+1) (-1))
      (cell t 0) (cell (t+1) 0) (cell (t+2) 0) (cell (t+3) 0) (f t) (f (t+1)))
    (ctr : repeats (fun t=>cell t 0) T P (2*(T+4*P)+1))
    (out : repeats f T P (2*(T+4*P)+1)) : False := by
  let phase (k : Fin 5) := (cell (T+k.val*P) (-1),cell (T+k.val*P+1) (-1))
  obtain ⟨i,j,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt phase (by decide)
  have pair : ∃ i j : Nat, i<j ∧ j≤4 ∧
      cell (T+i*P) (-1)=cell (T+j*P) (-1) ∧
      cell (T+i*P+1) (-1)=cell (T+j*P+1) (-1) := by
    have a:=congrArg Prod.fst e
    have b:=congrArg Prod.snd e
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨i,j,h,by omega,a,b⟩
    · exact ⟨j,i,h,by omega,a.symm,b.symm⟩
  obtain ⟨i,j,ij,cap,first,second⟩:=pair
  let A:=T+i*P
  let B:=T+j*P
  have lt : A<B := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right ij pos) _
  have le : B≤T+4*P := Nat.add_le_add_left (Nat.mul_le_mul_right _ cap) _
  have shift (s : Nat) : A+s+(j-i)*P=B+s := by
    dsimp [A,B]; rw [Nat.sub_mul]; have z:=Nat.mul_le_mul_right P (show i≤j by omega); omega
  have aligned {g : Nat→Bool} (period : repeats g T P (2*(T+4*P)+1)) (s : Nat) (hs : s≤B+1) :
      g (A+s)=g (B+s) := by
    rw [←shift s]
    exact (multiple period (A+s) (j-i) (by dsimp [A]; omega) (by rw [shift]; omega)).symm
  have center_ (s : Nat) (hs : s≤B+1) : cell (A+s) 0=cell (B+s) 0 := aligned ctr s hs
  have drive (s : Nat) (hs : s≤B+1) : f (A+s)=f (B+s) := aligned out s hs
  have left (s : Nat) : s≤B → cell (A+s) (-1)=cell (B+s) (-1) := by
    induction s using Nat.twoStepInduction with
    | zero => intro _; simpa only [Nat.add_zero] using first
    | one => exact fun _=>second
    | more s a b =>
      intro room
      rw [show A+(s+2)=A+s+2 by omega,show B+(s+2)=B+s+2 by omega,rec (A+s),rec (B+s)]
      have cnt (j : Nat) (h : s+j≤B+1) : cell (A+s+j) 0=cell (B+s+j) 0 := by
        simpa only [Nat.add_assoc] using center_ (s+j) h
      have nx : cell (A+s+1) (-1)=cell (B+s+1) (-1) := by
        simpa only [Nat.add_assoc] using b (by omega)
      have dx : f (A+s+1)=f (B+s+1) := by simpa only [Nat.add_assoc] using drive (s+1) (by omega)
      rw [a (by omega),nx,center_ s (by omega),cnt 1 (by omega),cnt 2 (by omega),
        cnt 3 (by omega),drive s (by omega),dx]
  apply window_jen lt (fun s hs=>center_ s (by omega))
  intro s hs
  have west:=left s (by omega)
  have cent : cell (A+s+1) 0=cell (B+s+1) 0 := by
    simpa only [Nat.add_assoc] using center_ (s+1) (by omega)
  have u:=cell_left' (A+s) 0
  have v:=cell_left' (B+s) 0
  change cell (A+s) (-1)=_ at u
  change cell (B+s) (-1)=_ at v
  rw [u,v,cent] at west
  exact (by decide : ∀ a b c : Bool,xor a b=xor a c → b=c) _ _ _ west

/-- Finitary nonlinear obstruction. If the center repeats on this interval,
    at least one genuine four-emission block breaks the same period within it. -/
theorem block_deadline (T P : Nat) (pos : 0<P)
    (ctr : repeats (fun t=>cell t 0) T P (2*(T+4*P)+1)) :
    ∃ t≥T, t+P≤2*(T+4*P)+1 ∧ Scale.response Q 2 (t+P) (-2)≠Scale.response Q 2 t (-2) := by
  by_contra! h
  exact deadline T P pos (compressed cell 0) advanceBlock
    (advance_block cell (fun _ _=>rfl) 0) ctr h

end Rule30Submission.ObserverWindow
