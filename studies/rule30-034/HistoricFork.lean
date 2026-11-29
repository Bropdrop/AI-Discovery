import R033

namespace Rule30Submission.HistoricFork
open _root_.Filter Topology Ruliology.CellularAutomata Rule30Jen Rule30MaskedJen
open Rule30Submission.LimitPair

-- A deterministic successor for each length-n window would cycle after the
-- first repeated window. The alphabet here will be a whole block of P bits.
private theorem branch {α : Type} [Fintype α] (b : Nat→α)
    (aper : ∀ i j, i<j → (∀ l,b (i+l)=b (j+l)) → False) (n : Nat) :
    ∃ i j, (∀ k<n,b (i+k)=b (j+k)) ∧ b (i+n)≠b (j+n) := by
  classical
  by_contra! det
  let W (i : Nat) (r : Fin n) := b (i+r.val)
  obtain ⟨i,j,ne,e⟩:=Finite.exists_ne_map_eq_of_infinite W
  have next (u v : Nat) (h : W u=W v) : b (u+n)=b (v+n) :=
    det u v (fun k hk=>congrFun h ⟨k,hk⟩)
  have step (u v : Nat) (h : W u=W v) : W (u+1)=W (v+1) := by
    funext r
    by_cases hit : r.val+1<n
    · simpa [W,Nat.add_assoc,Nat.add_comm 1] using congrFun h ⟨r.val+1,hit⟩
    · have end_ : 1+r.val=n := by have := r.isLt; omega
      simpa [W,Nat.add_assoc,end_] using next u v h
  have persists (l : Nat) : W (i+l)=W (j+l) := by
    induction l with
    | zero => exact e
    | succ l ih => exact step _ _ ih
  have eq (l : Nat) : b ((i+n)+l)=b ((j+n)+l) := by
    simpa only [Nat.add_right_comm _ n l] using next _ _ (persists l)
  rcases lt_or_gt_of_ne ne with h|h
  · exact aper (i+n) (j+n) (by omega) eq
  · exact aper (j+n) (i+n) (by omega) (fun l=>(eq l).symm)

-- Both occurrences end at the same phase; every one of the n preceding
-- bits agrees and the current bits disagree. Neither index can stay early.
private theorem windows (N P : Nat) (pos : 0<P) (f : Nat→Bool)
    (np : ¬EventuallyPeriodic f) (n : Nat) :
    ∃ r : Fin P, ∃ a b : Nat,n≤a ∧ n≤b ∧
      (∀ d,0<d → d≤n → f (N+r.val+a*P-d)=f (N+r.val+b*P-d)) ∧
      f (N+r.val+a*P)≠f (N+r.val+b*P) := by
  let B (i : Nat) (r : Fin P) := f (N+i*P+r.val)
  have aper (i j : Nat) (lt : i<j) (repeats : ∀ l,B (i+l)=B (j+l)) : False := by
    apply np
    refine ⟨N+i*P,(j-i)*P,Nat.mul_pos (by omega) pos,?_⟩
    intro t later
    let z:=t-(N+i*P)
    have split := Nat.div_add_mod' z P
    have order := Nat.sub_add_cancel (Nat.le_of_lt lt)
    have off := congrArg (fun a:Nat=>a*P) order
    simp only [Nat.add_mul] at off
    have e := congrFun (repeats (z/P)) ⟨z%P,Nat.mod_lt _ pos⟩
    dsimp only [B] at e
    rw [Nat.add_mul,Nat.add_mul] at e
    have zdef : z+(N+i*P)=t := Nat.sub_add_cancel later
    convert e.symm using 2 <;> omega
  obtain ⟨i,j,h,e⟩:=branch B aper n
  have diff : ∃ r:Nat,r<P ∧ f (N+(i+n)*P+r)≠f (N+(j+n)*P+r) := by
    by_contra! equal
    exact e (funext (fun r=>equal r.val r.isLt))
  let r:=Nat.find diff
  have first:=Nat.find_spec diff
  have early (z : Nat) (less : z<r) : f (N+(i+n)*P+z)=f (N+(j+n)*P+z) := by
    by_contra! off
    exact (Nat.find_min diff less) ⟨lt_trans less first.1,off⟩
  refine ⟨⟨r,first.1⟩,i+n,j+n,by omega,by omega,?_,?_⟩
  · intro d positive room
    let z:=n*P+r-d
    have wide:=Nat.le_mul_of_pos_right n pos
    have arith : N+r+(i+n)*P-d=N+i*P+z := by dsimp [z]; rw [Nat.add_mul]; omega
    have arith' : N+r+(j+n)*P-d=N+j*P+z := by dsimp [z]; rw [Nat.add_mul]; omega
    rw [arith,arith']
    by_cases past : z<n*P
    · have q : z/P<n := (Nat.div_lt_iff_lt_mul pos).mpr past
      have v := congrFun (h (z/P) q) ⟨z%P,Nat.mod_lt _ pos⟩
      have eq:=Nat.div_add_mod' z P
      dsimp only [B] at v
      rw [Nat.add_mul,Nat.add_mul] at v
      convert v using 2 <;> omega
    · have v:=early (z-n*P) (by dsimp [z] at *; omega)
      rw [Nat.add_mul,Nat.add_mul] at v
      convert v using 2 <;> omega
  · simpa only [Nat.add_right_comm N r] using first.2

private theorem sampled_of (N P : Nat) (idx : Nat→Nat) (late : ∀ n,n ≤ idx n)
    (U : World) (limit : ∀ q, ∀ᶠ n in atTop,sample N P (idx n) q=U q) : Sampled N P U := by
  let φ (n : Nat) : Nat := Nat.rec 0 (fun _ old=>idx old+1) n
  have strict : StrictMono φ := strictMono_nat_of_lt_succ (fun n=>by
    change φ n < idx (φ n)+1; have :=late (φ n); omega)
  refine ⟨idx ∘ φ,strictMono_nat_of_lt_succ (fun n=>?_),fun q=>strict.tendsto_atTop.eventually (limit q)⟩
  change idx (φ n) < idx (φ (n+1))
  exact (Nat.lt_succ_self _).trans_le (late (φ (n+1)))

def read (g : Bool→Bool→Bool) (U : World) (t : Int) := g (U (t,0)) (U (t,1))

/-- Two limits of the actual singleton at a common phase agree on the
whole strict past of the observation and differ at the very next bit. -/
theorem extract (N P : Nat) (pos : 0<P) (g : Bool→Bool→Bool)
    (np : ¬EventuallyPeriodic (fun t=>g (cell t 0) (cell t 1))) :
    ∃ r : Fin P, ∃ U V : World, Sampled (N+r.val) P U ∧ Sampled (N+r.val) P V ∧
      (∀ t:Int,t<0 → read g U t=read g V t) ∧ read g U 0≠read g V 0 := by
  let f (t : Nat):=g (cell t 0) (cell t 1)
  choose r a b ha hb past split using windows N P pos f np
  let X (n : Nat):=sample (N+(r n).val) P (a n)
  let Y (n : Nat):=sample (N+(r n).val) P (b n)
  obtain ⟨⟨⟨U,V⟩,p⟩,φ,strict,lim⟩:=CompactSpace.tendsto_subseq (fun n=>((X n,Y n),r n))
  have phase : ∀ᶠ k in atTop,r (φ k)=p := by
    have h:=lim.snd_nhds
    rw [nhds_discrete] at h
    exact tendsto_pure.mp h
  have u (q : Int×Int) : ∀ᶠ k in atTop,X (φ k) q=U q := by
    have h:=tendsto_pi_nhds.mp (lim.fst_nhds.fst_nhds) q
    rw [nhds_discrete] at h
    exact tendsto_pure.mp h
  have v (q : Int×Int) : ∀ᶠ k in atTop,Y (φ k) q=V q := by
    have h:=tendsto_pi_nhds.mp (lim.fst_nhds.snd_nhds) q
    rw [nhds_discrete] at h
    exact tendsto_pure.mp h
  refine ⟨p,U,V,sampled_of (N+p.val) P (a ∘ φ) (fun n=>(strict.id_le n).trans (ha _)) U ?_,
    sampled_of (N+p.val) P (b ∘ φ) (fun n=>(strict.id_le n).trans (hb _)) V ?_,?_,?_⟩
  · intro q
    filter_upwards [phase,u q] with k e h
    simpa only [X,e,Function.comp_apply] using h
  · intro q
    filter_upwards [phase,v q] with k e h
    simpa only [Y,e,Function.comp_apply] using h
  · intro t negative
    have joint:=((u (t,0)).and (u (t,1))).and ((v (t,0)).and (v (t,1)))
    obtain ⟨k,later,⟨u0,u1⟩,v0,v1⟩:=( (eventually_ge_atTop (-t).toNat).and joint).exists
    have enough:=later.trans (strict.id_le k)
    have Uage:=(ha (φ k)).trans (Nat.le_mul_of_pos_right (a (φ k)) pos)
    have Vage:=(hb (φ k)).trans (Nat.le_mul_of_pos_right (b (φ k)) pos)
    unfold read
    rw [←u0,←u1,←v0,←v1]
    have e:=past (φ k) (-t).toNat (by omega) enough
    simp only [X,Y,sample]
    convert e using 2 <;> dsimp [f] <;> congr 2 <;> omega
  · have joint:=((u (0,0)).and (u (0,1))).and ((v (0,0)).and (v (0,1)))
    obtain ⟨k,⟨u0,u1⟩,v0,v1⟩:=joint.exists
    unfold read
    rw [←u0,←u1,←v0,←v1]
    simpa only [X,Y,sample,Int.add_zero,Int.toNat_natCast,f] using split (φ k)

theorem masked (N P : Nat) (pos : 0<P) (per : ∀ t≥N,cell (t+P) 0=cell t 0) :
    ∃ r : Fin P, ∃ U V : World, Sampled (N+r.val) P U ∧ Sampled (N+r.val) P V ∧
      (∀ t:Int,t<0 → (U (t,0)||U (t,1))=(V (t,0)||V (t,1))) ∧
      (U (0,0)||U (0,1))≠(V (0,0)||V (0,1)) :=
  extract N P pos Bool.or (orCol_not_eventuallyPeriodic 0 ⟨N,P,pos,per⟩)

theorem raw (N P : Nat) (pos : 0<P) (per : ∀ t≥N,cell (t+P) 0=cell t 0) :
    ∃ r : Fin P, ∃ U V : World, Sampled (N+r.val) P U ∧ Sampled (N+r.val) P V ∧
      (∀ t:Int,t<0 → U (t,1)=V (t,1)) ∧ U (0,1)≠V (0,1) :=
  extract N P pos (fun _ b=>b) (fun h=>jen 0 1 (by decide) ⟨⟨N,P,pos,per⟩,h⟩)

end Rule30Submission.HistoricFork
