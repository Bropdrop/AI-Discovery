import MovingPoly
import EastFold

namespace Rule30Submission.Flux
open Ruliology.CellularAutomata Rule30Jen Rule30Diagonals
open Rule30Submission.SourceMemory Rule30Submission.MovingPoly Rule30Submission.EastFold

private theorem source_flux (j t : Nat) :
    eastern (j+1) t = xor (xor (R (j+2) (t+1)) (R (j+2) t))
                          (xor (R (j+1) t) (R j t)) := by
  have bond : eastern (j+1) t = (R (j+1) t && R j t) := by
    unfold eastern Q R
    rw [show (t:Int)-(j+1:Nat)+1=t-j by omega]
  rw [bond,R_step]
  exact (by decide : ∀ a b c : Bool,(b && c)=xor (xor (xor a (b || c)) a) (xor b c)) _ _ _

private theorem additive (n : Nat) (f g : Nat→Bool) (t : Nat) :
    action n (fun s => xor (f s) (g s)) t=xor (action n f t) (action n g t) := by
  induction n using Nat.twoStepInduction generalizing t with
  | zero => rfl
  | one => rfl
  | more n ih jh =>
    change xor (action (n+1) (fun s => xor (f s) (g s)) t)
      (xor (action n (fun s => xor (f s) (g s)) (t+1)) (action n (fun s => xor (f s) (g s)) t)) =
      xor (xor (action (n+1) f t) (xor (action n f (t+1)) (action n f t)))
          (xor (action (n+1) g t) (xor (action n g (t+1)) (action n g t)))
    rw [jh,ih,ih]
    exact (by decide : ∀ a b c d e f : Bool, xor (xor a b) (xor (xor c d) (xor e f)) =
       xor (xor a (xor c e)) (xor b (xor d f))) _ _ _ _ _ _

private theorem shifted (n : Nat) (f : Nat→Bool) (t : Nat) :
    action n (fun j => f (j+1)) t=action n f (t+1) := by
  induction n using Nat.twoStepInduction generalizing t with
  | zero => rfl
  | one => rfl
  | more n ih jh => simp only [action,MovingPoly.read,jh,ih]

def Law (S V : Nat → Nat → Bool) : Prop := ∀ j t,
  S (j+1) t = xor (xor (V (j+2) (t+1)) (V (j+2) t)) (xor (V (j+1) t) (V j t))

private theorem read_source (S V : Nat → Nat → Bool) (law : Law S V) (n j t : Nat) :
    action n (S (j+1)) t =
      xor (xor (action n (V (j+2)) (t+1)) (action n (V (j+2)) t))
          (xor (action n (V (j+1)) t) (action n (V j) t)) := by
  have e := funext (law j)
  rw [e,additive,additive,additive,shifted n (V (j+2)) t]

-- j is the excluded outer neighboring diagonal. The first included bond is j+1.
def shellFlux (S : Nat → Nat → Bool) (j : Nat) : Nat → Nat → Bool
  | 0,t => action 0 (S (j+1)) t
  | k+1,t => xor (shellFlux S j k t) (action (k+1) (S (j+1+(k+1))) t)

theorem shell_boundary (S V : Nat → Nat → Bool) (law : Law S V) (j k t : Nat) :
    shellFlux S j k t = xor (V j t)
      (xor (action (k+1) (V (j+1+k)) t)
        (xor (action k (V (j+2+k)) (t+1)) (action k (V (j+2+k)) t))) := by
  induction k with
  | zero =>
    change S (j+1) t=xor (V j t)
      (xor (V (j+1) t) (xor (V (j+2) (t+1)) (V (j+2) t)))
    rw [law]
    exact (by decide : ∀ a b c d : Bool,xor (xor a b) (xor c d)=xor d (xor c (xor a b))) _ _ _ _
  | succ k ih =>
    rw [shellFlux,ih,show j+1+(k+1)=(j+1+k)+1 by omega,read_source S V law]
    simp only [show j+1+k+2=j+2+(k+1) by omega,show j+1+k+1=j+2+k by omega]
    change xor (xor _ (xor _ (xor _ _))) (xor (xor _ _) (xor _ _)) =
      xor _ (xor (xor (action (k+1) (V (j+2+k)) t)
        (xor (action k (V (j+2+k)) (t+1)) (action k (V (j+2+k)) t))) (xor _ _))
    exact (by decide : ∀ a b c d e f g : Bool,
      xor (xor a (xor b (xor c d))) (xor (xor e f) (xor g b)) =
      xor a (xor (xor g (xor c d)) (xor e f))) _ _ _ _ _ _ _

def western (h t : Nat) := Q t ((h:Int)-t)
def paired (h t : Nat) := xor (eastern h t) (western h t)
def difference (h t : Nat) := xor (R h t) (D h t)

private theorem west_law : Law western D := by
  intro j t
  have prod : western (j+1) t=(D (j+1) t && D (j+2) t) := by
    unfold western Q D
    rw [show ((j+1:Nat):Int)-t+1=(j+2:Nat)-t by omega]
  rw [prod,D_step]
  exact (by decide : ∀ a b c : Bool,(b && c)=xor (xor (xor a (b || c)) c) (xor b a)) _ _ _

theorem paired_law : Law paired difference := by
  intro j t
  simp only [paired,difference,source_flux j t,west_law j t]
  exact (by decide : ∀ a b c d e f g h : Bool,
    xor (xor (xor a b) (xor c d)) (xor (xor e f) (xor g h)) =
      xor (xor (xor a e) (xor b f)) (xor (xor c g) (xor d h))) _ _ _ _ _ _ _ _

theorem paired_boundary (j k t : Nat) :
    shellFlux paired j k t = xor (difference j t)
      (xor (action (k+1) (difference (j+1+k)) t)
        (xor (action k (difference (j+2+k)) (t+1)) (action k (difference (j+2+k)) t))) :=
  shell_boundary _ _ paired_law j k t

theorem east_boundary (j k t : Nat) :
    shellFlux eastern j k t = xor (R j t)
      (xor (action (k+1) (R (j+1+k)) t)
        (xor (action k (R (j+2+k)) (t+1)) (action k (R (j+2+k)) t))) :=
  shell_boundary _ _ source_flux j k t

end Rule30Submission.Flux
