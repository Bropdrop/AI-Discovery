import MaskFlux

namespace Rule30Submission.MaskTower
open Rule30Submission.SourceMemory Rule30Submission.NestTransfer Rule30Submission.MaskFlux

/-- For either side, each compression inserts its current exterior value and
    samples the earlier edge corrections at twice the coarse time. -/
def flux (side : (Nat → Field) → Nat → Bool) : Nat → (Nat → Field) → Nat → Bool
  | 0, _, _ => false
  | r+1,q,t => xor (side (compress r q) t) (flux side r q (2*t))

private theorem parity_congr (n : Nat) (f g : Nat → Bool)
    (eqv : ∀ k, k<n → f k=g k) : parity f n=parity g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [parity,parity,ih (fun k h => eqv k (by omega)),eqv n (by omega)]

/-- At level r, the contribution generated at level k is read at coarse time
    2^(r-1-k) t; additions are parity over 0 ≤ k < r. -/
theorem flux_formula (side : (Nat → Field) → Nat → Bool) (r : Nat)
    (q : Nat → Field) (t : Nat) :
    flux side r q t =
      parity (fun k => side (compress k q) (2^(r-1-k)*t)) r := by
  induction r generalizing t with
  | zero => rfl
  | succ r ih =>
    rw [flux,ih,parity]
    have h (k : Nat) (hk : k<r) : 2^(r-1-k)*(2*t)=2^((r+1)-1-k)*t := by
      rw [show (r+1)-1-k=(r-1-k)+1 by omega,Nat.pow_succ,Nat.mul_assoc]
    have e := parity_congr r
      (fun k => side (compress k q) (2^(r-1-k)*(2*t)))
      (fun k => side (compress k q) (2^((r+1)-1-k)*t))
      (fun k hk => congrArg (side (compress k q)) (h k hk))
    rw [e]
    simp [Bool.xor_comm]

private theorem compress_add (a b : Nat) (q : Nat → Field) :
    compress (a+b) q=compress b (compress a q) := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg (fun v => effective v 0 0) ih

/-- Exact composition over a cut in the list of compression levels. -/
theorem flux_add (side : (Nat → Field) → Nat → Bool) (a b : Nat)
    (q : Nat → Field) (t : Nat) :
    flux side (a+b) q t =
      xor (flux side b (compress a q) t) (flux side a q (2^b*t)) := by
  induction b generalizing t with
  | zero => simp [flux]
  | succ b ih =>
    rw [Nat.add_succ,flux,flux,compress_add,ih,←Bool.xor_assoc,Nat.pow_succ,Nat.mul_assoc]

/-- The masked dyadic transfer differs from masking the transferred source
    only on the two boundary rays, with both corrections given by flux_formula. -/
theorem tower (r : Nat) (q : Nat → Field) :
    compress r (mask q) =
      plus (mask (compress r q)) (edge (flux outR r q) (flux outL r q)) := by
  induction r with
  | zero =>
    funext t x
    simp [compress,flux,plus,add,edge]
  | succ r ih =>
    rw [compress,ih,linear,step,edge_step]
    funext t x
    simp only [compress,flux,plus,add,edge]
    exact (by decide : ∀ a e w b c f g : Bool,
      xor (xor a (xor (e && b) (w && c))) (xor (e && f) (w && g)) =
      xor a (xor (e && xor b f) (w && xor c g))) _ _ _ _ _ _ _

/-- Compressing a boundary ray never produces an interior term. -/
theorem compress_edge (r : Nat) (u v : Nat → Bool) :
    compress r (edge u v)=edge (fun t => u (2^r*t)) (fun t => v (2^r*t)) := by
  induction r with
  | zero => simp [compress]
  | succ r ih =>
    rw [compress,ih,edge_step]
    simp only [Nat.pow_succ,Nat.mul_assoc]

/-- At width 2^r w, the boundary observation reads only every 2^r-th pair of
    bits. This identity applies to the actual accumulated edge flux as well. -/
theorem edge_observe (r w : Nat) (u v : Nat → Bool) :
    Scale.response (edge u v) (2^r*w) 0 0 =
      Scale.response (edge (fun t => u (2^r*t)) (fun t => v (2^r*t))) w 0 0 := by
  simpa only [Nat.mul_zero,mul_zero,compress_edge] using
    NestTransfer.tower r (edge u v) w 0 0

theorem edge_dyadic (r : Nat) (u v : Nat → Bool) :
    Scale.response (edge u v) (2^r) 0 0=xor (u 0) (v 0) := by
  simpa [Scale.response,edge] using edge_observe r 1 u v


open Rule30Submission.Scale Rule30Submission.RayAction Rule30Submission.MovingPoly

private theorem vertex_ray (f : Nat → Bool) (k : Nat) :
    readRay 0 f (k+1) 0=action k f 0 := by
  induction k using Nat.twoStepInduction with
  | zero => simp [readRay,response,ray,action,MovingPoly.read]
  | one => simp [readRay,response,ray,action,MovingPoly.read]
  | more k ih jh =>
    change xor (xor (xor (readRay 0 f (k+2) 1) (readRay 0 f (k+2) 0))
      (readRay 0 f (k+1) 0))
      (xor (ray 0 f 0 (0-(k+2:Nat))) (ray 0 f 0 (0+(k+2:Nat))))=_
    have shifted : readRay 0 f (k+2) 1=action k f 1 := by
      simpa only [show 1+k+1=k+2 by omega] using
        ray_mask 0 f k 1 1 (by decide) (by decide)
    simp only [shifted,jh,ih,ray,decide_eq_false (by omega : (0:Int)-(k+2:Nat)≠(0:Nat)-(0:Nat)),
      decide_eq_false (by omega : (0:Int)+(k+2:Nat)≠(0:Nat)-(0:Nat)),
      Bool.false_and,Bool.xor_false,action,MovingPoly.read,Nat.zero_add]
    simp [Bool.xor_comm]

/-- The arbitrary-width response of the entire two-sided error needs just the
    known one-dimensional moving-ray action applied to the two flux streams. -/
theorem edge_action (k : Nat) (u v : Nat → Bool) :
    response (edge u v) (k+1) 0 0=xor (action k u 0) (action k v 0) := by
  have split : edge u v=fun t => add (ray 0 u t) (Region.reflect (ray 0 v) t) := by
    funext t x
    simp only [edge,add,ray,Region.reflect,Int.natCast_zero,sub_zero,
      show -x=(t:Int) ↔ x= -(t:Int) by omega]
  rw [split,Region.linear,Region.reflection,Int.neg_zero]
  exact congrArg₂ xor (vertex_ray u k) (vertex_ray v k)

/-- A second sparse-width family, with the sole sampled age moving to infinity. -/
theorem edge_three_dyadic (r : Nat) (u v : Nat → Bool) :
    response (edge u v) (3*2^r) 0 0 = xor (u (2^r)) (v (2^r)) := by
  have pp := Nat.two_pow_pos r
  rw [show 3*2^r=(3*2^r-1)+1 by omega,edge_action,shifted_read,shifted_read,Nat.zero_add]

end Rule30Submission.MaskTower
