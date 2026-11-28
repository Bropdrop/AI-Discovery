import OEISFamily

namespace GeneralizedParity.ModEightCoeff
open GeneralizedParity

private def pre (f : Nat → Int) (n : Nat) : Int := ((List.range n).map f).sum
private def conv (a b : Nat → Int) (n : Nat) : Int :=
  pre (fun i => a i*b (n-i)) (n+1)
private def E (t : Int) (m : Nat) := familyCoeff t (2*m)
private def O (t : Int) (m : Nat) := familyCoeff t (2*m+1)
private def C (n : Nat) := familyCoeff 1 n

private theorem pre_succ (f : Nat → Int) (n : Nat) : pre f (n+1)=pre f n+f n := by
  simp [pre,List.range_succ]
private theorem pre_congr {f g : Nat → Int} (n : Nat) (h : ∀ i<n,f i=g i) :
    pre f n=pre g n := by
  unfold pre; congr 1; apply List.map_congr_left; intro i hi; exact h i (List.mem_range.mp hi)
private theorem pre_double (f : Nat → Int) (m : Nat) :
    pre f (2*m) = pre (fun i => f (2*i)) m + pre (fun i => f (2*i+1)) m := by
  induction m with
  | zero => simp [pre]
  | succ m ih =>
    rw [show 2*(m+1)=2*m+1+1 by omega,pre_succ,pre_succ,ih,pre_succ,pre_succ]
    omega
private theorem conv_comm (a b : Nat → Int) (n : Nat) : conv a b n=conv b a n := by
  have hr : (List.range (n+1)).reverse = (List.range (n+1)).map (fun i => n-i) := by
    conv => lhs; rw [List.range_eq_range',List.reverse_range']
    simp
  let f := fun i => a i*b (n-i)
  have hs : ((List.range (n+1)).map f).sum =
       (((List.range (n+1)).reverse).map f).sum := by rw [List.map_reverse,List.sum_reverse_int]
  change ((List.range (n+1)).map f).sum=_
  rw [hs,hr,List.map_map]
  unfold conv pre
  congr 1
  apply List.map_congr_left
  intro i hi
  have := List.mem_range.mp hi
  simp [f,Function.comp,show n-(n-i)=i by omega,Int.mul_comm]
private theorem sq_conv (a : Nat → Int) (n : Nat) : squareCoeff a 0 n=conv a a n := by
  simp [squareCoeff,conv,pre]

private theorem E_succ (t : Int) (m : Nat) : E t (m+1) = 2*t*conv (E t) (O t) m := by
  unfold E
  rw [show 2*(m+1)=2*m+1+1 by omega,family_step,if_neg (show (2*m+1)%2≠0 by omega),sq_conv]
  let a := familyCoeff t
  let f := fun i => a i*a (2*m+1-i)
  have hs : conv a a (2*m+1) = pre (fun i => f (2*i)) (m+1) + pre (fun i => f (2*i+1)) (m+1) := by
    unfold conv
    rw [show 2*m+1+1=2*(m+1) by omega]
    exact pre_double f (m+1)
  have h1 : pre (fun i => f (2*i)) (m+1) = conv (E t) (O t) m := by
    apply pre_congr; intro i hi
    simp only [f, a, E, O,show 2*m+1-2*i=2*(m-i)+1 by omega]
  have h2 : pre (fun i => f (2*i+1)) (m+1) = conv (O t) (E t) m := by
    apply pre_congr; intro i hi
    simp only [f,a,E,O,show 2*m+1-(2*i+1)=2*(m-i) by omega]
  change t * conv a a (2*m+1)=2*t*conv (E t) (O t) m
  rw [hs,h1,h2,conv_comm (O t)]
  grind only
private theorem O_succ (t : Int) (m : Nat) :
    O t (m+1) = conv (E t) (E t) (m+1)+conv (O t) (O t) m := by
  let a := familyCoeff t
  let f := fun i => a i*a (2*(m+1)-i)
  have hs : conv a a (2*(m+1)) = pre (fun i => f (2*i)) (m+1) +
      pre (fun i => f (2*i+1)) (m+1) + f (2*(m+1)) := by
    unfold conv
    exact (pre_succ f _).trans (congrArg (·+f (2*(m+1))) (pre_double f _))
  have h1 : pre (fun i => f (2*i)) (m+1)+f (2*(m+1))=conv (E t) (E t) (m+1) := by
    unfold conv
    conv => rhs; rw [pre_succ]
    congr 1
    · apply pre_congr; intro i hi
      simp only [f,a,E, show 2*(m+1)-2*i=2*(m+1-i) by omega]
    · simp [f,a,E]
  have h2 : pre (fun i => f (2*i+1)) (m+1)=conv (O t) (O t) m := by
    apply pre_congr; intro i hi
    simp only [f,a,O,show 2*(m+1)-(2*i+1)=2*(m-i)+1 by omega]
  unfold O
  rw [family_step,if_pos (show 2*(m+1)%2=0 by omega),Int.one_mul,sq_conv]
  change conv a a (2*(m+1))=conv (E t) (E t) (m+1)+conv (O t) (O t) m
  rw [hs,←h1,h2]
  omega


private theorem pre_head (f : Nat → Int) (n : Nat) : pre f (n+1)=f 0+pre (fun i=>f (i+1)) n := by
  unfold pre; rw [List.range_succ_eq_map]; simp [List.map_map]; rfl

private theorem conv_one_side (a b : Nat → Int) (m : Nat) :
    conv a b (m+1)=a 0*b (m+1)+conv (fun i=>a (i+1)) b m := by
  unfold conv; conv => lhs; rw [pre_head]
  simp only [Nat.sub_zero]
  congr 1
  apply pre_congr; intro i hi
  rw [show m+1-(i+1)=m-i by omega]

private theorem conv_peel (a b : Nat → Int) (m : Nat) :
    conv a b (m+2)=a 0*b (m+2)+a (m+2)*b 0+
        conv (fun i=>a (i+1)) (fun i=>b (i+1)) m := by
  rw [conv_one_side,conv_comm (fun i=>a (i+1)),conv_one_side,
       conv_comm (fun i=>b (i+1)),Int.mul_comm (b 0),show m+1+1=m+2 by omega]
  omega

private theorem conv_zero (a b : Nat → Int) : conv a b 0=a 0*b 0 := by
  simp [conv,pre,List.range_succ]
private theorem pre_scale (c : Int) (f : Nat → Int) (m : Nat) :
    pre (fun i=>c*f i) m = c*pre f m := by
  induction m with
  | zero => simp [pre]
  | succ m ih => rw [pre_succ,pre_succ,ih,Int.mul_add]

private theorem conv_scale (a b : Nat → Int) (c d : Int) (m : Nat) :
    conv (fun i=>c*a i) (fun i=>d*b i) m = (c*d)*conv a b m := by
  unfold conv; rw [←pre_scale]
  apply pre_congr; intro i hi; grind only

private theorem pre_mod {f g:Nat → Int} (M : Int) (n : Nat)
    (h : ∀ i<n,f i%M=g i%M) : pre f n%M=pre g n%M := by
  induction n with
  | zero => simp [pre]
  | succ n ih =>
    rw [pre_succ,pre_succ,Int.add_emod,Int.add_emod (pre g n),h n (by omega),
      ih (fun i hi=>h i (by omega))]

private theorem conv_mod {a b c d: Nat → Int} (M : Int) (m : Nat)
    (ha : ∀ i≤m,a i%M=c i%M) (hb : ∀ i≤m,b i%M=d i%M) :
    conv a b m%M=conv c d m%M := by
  apply pre_mod; intro i hi
  rw [Int.mul_emod,Int.mul_emod (c i),ha i (by omega),hb (m-i) (by omega)]

private theorem E0 (t : Int) : E t 0=1 := family_zero t
private theorem O0 (t : Int) : O t 0=1 := by
  simp [O,family_step,squareCoeff,List.range_succ,family_zero]
private theorem C0 : C 0=1 := family_zero 1
private theorem Cnext (n : Nat) : C (n+1)=conv C C n := by unfold C; simp only [family_step,ite_self,Int.one_mul,sq_conv]

private def Q (t : Int) (m : Nat) := t*conv (E t) (O t) m
private theorem E_Q (t :Int) (m : Nat) : E t (m+1)=2*Q t m := by
  rw [E_succ,Q,Int.mul_assoc]
private theorem Q0 (t : Int) : Q t 0=t := by simp [Q,conv_zero,E0,O0]
private theorem EEsucc (t : Int) (m : Nat) :
    conv (E t) (E t) (m+2)=4*Q t (m+1)+4*conv (Q t) (Q t) m := by
  rw [conv_peel,E0,E_Q]
  have sh : (fun i=>E t (i+1))=(fun i=>2*Q t i) := funext (E_Q t)
  rw [sh,conv_scale,Int.one_mul,Int.mul_one]; omega
private theorem EEone (t : Int) : conv (E t) (E t) 1=4*t := by
  rw [conv_one_side,conv_zero,E0,E_Q,Q0]
  simp; omega
private theorem EEeven (t : Int) (m : Nat) : conv (E t) (E t) (m+1)%4=0 := by
  cases m with
  | zero => rw [EEone]; omega
  | succ m => rw [EEsucc]; omega
private theorem Qmod (t : Int) (m : Nat) : Q t m %2 = (t*O t m)%2 := by
  cases m with
  | zero => rw [Q0,O0,Int.mul_one]
  | succ m =>
    unfold Q
    rw [conv_one_side,E0,Int.one_mul]
    have sh : (fun i=>E t (i+1))=(fun i=>2*Q t i) := funext (E_Q t)
    have cs := conv_scale (Q t) (O t) 2 1 m
    simp only [Int.one_mul,Int.mul_one] at cs
    rw [sh,cs,Int.mul_add]
    grind only

private theorem square_eq_mod_two (a : Int) : (a*a)%2=a%2 := by
  rw [Int.mul_emod]
  have h : a%2=0 ∨ a%2=1 := by omega
  rcases h with h|h <;> simp [h]
private theorem EEeight (t : Int) (m : Nat) : conv (E t) (E t) (m+2)%8=0 := by
  rw [EEsucc]
  have hQ := Qmod t (m+1)
  have hconv := conv_mod 2 m (fun i _=>Qmod t i) (fun i _=>Qmod t i)
  rw [conv_scale] at hconv
  have hO : O t (m+1)%2 = conv (O t) (O t) m%2 := by
    rw [O_succ]
    have := EEeven t m
    omega
  have hmul : (t*O t (m+1))%2=((t*t)*conv (O t) (O t) m)%2 := by
    rw [Int.mul_emod t,Int.mul_emod (t*t),square_eq_mod_two,hO]
  omega


private theorem Omod_four (t : Int) (m : Nat) : O t m%4=C m%4 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    cases m with
    | zero => rw [O0,C0]
    | succ m =>
      rw [O_succ,Cnext]
      have hc := conv_mod 4 m (fun i hi=>ih i (by omega)) (fun i hi=>ih i (by omega))
      have he := EEeven t m
      omega
private theorem int_square_eight (a b : Int) (h : a%4=b%4) : (a*a)%8=(b*b)%8 := by
  obtain ⟨k,hk⟩ : ∃ k:Int, a=b+4*k := ⟨(a-b)/4,by omega⟩
  rw [hk]
  have sq : (b+4*k)*(b+4*k)=b*b+8*(b*k+2*k*k) := by grind only
  rw [sq]; omega
private theorem conv_sq_eight {a b:Nat → Int} (n : Nat)
    (h : ∀ i, a i%4=b i%4) : conv a a n%8=conv b b n%8 := by
  induction n using Nat.strongRecOn generalizing a b with
  | ind n ih =>
    cases n with
    | zero => rw [conv_zero,conv_zero]; exact int_square_eight _ _ (h 0)
    | succ m =>
      have prod (j : Nat) : (a 0*a j)%4=(b 0*b j)%4 := by
        rw [Int.mul_emod, Int.mul_emod (b 0), h 0,h j]
      cases m with
      | zero =>
        rw [conv_one_side,conv_one_side,conv_zero,conv_zero]
        simp only [Nat.zero_add]
        rw [Int.mul_comm (a 1), Int.mul_comm (b 1)]
        have := prod 1
        omega
      | succ m =>
        rw [conv_peel,conv_peel,Int.mul_comm (a (m+2)),Int.mul_comm (b (m+2))]
        have hinner := ih m (by omega) (fun i=>h (i+1))
        have := prod (m+2)
        omega

/-- Every odd coefficient from index 5 onward agrees modulo eight
with the corresponding Catalan coefficient. The Catalan sequence on the right
is the weight-one specialization of the standard Catalan recurrence. -/
theorem odd_family_mod_eight (t : Int) (m : Nat) :
    familyCoeff t (2*(m+2)+1)%8=familyCoeff 1 (m+2)%8 := by
  change O t (m+2)%8=C (m+2)%8
  rw [O_succ,Cnext]
  rw [show m+1+1=m+2 by omega]
  have he := EEeight t m
  have hc := conv_sq_eight (m+1) (Omod_four t)
  omega

/-- Its even-index companion holds from index 4 onward. -/
theorem even_family_mod_eight (t : Int) (m : Nat) :
    familyCoeff t (2*(m+2))%8=(6*t*familyCoeff 1 (m+1))%8 := by
  change E t (m+2)%8=(6*t*C (m+1))%8
  rw [E_succ,conv_one_side,E0,Int.one_mul]
  have sh : (fun i=>E t (i+1))=(fun i=>2*Q t i) := funext (E_Q t)
  have cs := conv_scale (Q t) (O t) 2 1 m
  simp only [Int.one_mul,Int.mul_one] at cs
  rw [sh,cs]
  have ho4 := Omod_four t
  have ho2 (i : Nat) : O t i%2=C i%2 := by have := ho4 i; omega
  have hq2 (i : Nat) : Q t i%2=(t*C i)%2 := by
    rw [Qmod,Int.mul_emod,Int.mul_emod t (C i),ho2]
  have mixed := conv_mod 2 m (fun i _=>hq2 i) (fun i _=>ho2 i)
  have scaled := conv_scale C C t 1 m
  simp only [Int.one_mul,Int.mul_one] at scaled
  rw [scaled,← Cnext] at mixed
  have h1 : (t*O t (m+1))%4=(t*C (m+1))%4 := by
    rw [Int.mul_emod,Int.mul_emod t (C _),ho4]
  have h2 : (t*conv (Q t) (O t) m)%2=(t*C (m+1))%2 := by
    rw [Int.mul_emod,mixed,← Int.mul_emod,← Int.mul_assoc,Int.mul_emod (t*t),
        square_eq_mod_two,← Int.mul_emod]
  have hlin (a b : Int) : 2*t*(a+2*b)=2*(t*a)+4*(t*b) := by grind only
  rw [hlin,Int.mul_assoc]
  omega

#print axioms odd_family_mod_eight
#print axioms even_family_mod_eight
end GeneralizedParity.ModEightCoeff
