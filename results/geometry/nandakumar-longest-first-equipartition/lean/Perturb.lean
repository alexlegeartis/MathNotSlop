import Core
namespace GreedyCut
open Set Filter
open scoped Topology
def areaPoly (C p q z s t : ℝ) : ℝ := C+p*s+q*t+z*s*t
def chordSq (a b u v : Pt) (s t : ℝ) : ℝ :=
  lenSq (a+s • u) (b+t • v)
def nzSq (v : Pt) : ℝ := lenSq v 0
theorem nzSq_pos {v : Pt} (h : v≠0) : 0<nzSq v := lt_of_le_of_ne (length_nonneg _ _) (fun e=>h ((len_eq_zero v 0).mp e.symm))
theorem nzSq_nonneg (v : Pt) : 0≤nzSq v := length_nonneg _ _
private theorem near_pair {a : ℝ} {f g : ℝ→ℝ×ℝ}
    (hf : ContinuousAt f a) (hg : ContinuousAt g a)
    (hfa : f a∈Ioo 0 1 ×ˢ Ioo 0 1) (hga : g a∈Ioo 0 1 ×ˢ Ioo 0 1) :
    ∃ r>a, f r∈Ioo 0 1 ×ˢ Ioo 0 1 ∧ g r∈Ioo 0 1 ×ˢ Ioo 0 1 := by
  let B : Set (ℝ×ℝ) := Ioo 0 1 ×ˢ Ioo 0 1
  have ho : IsOpen B := isOpen_Ioo.prod isOpen_Ioo
  have h1 : ∀ᶠ r in 𝓝 a, f r∈B := hf.eventually (ho.mem_nhds hfa)
  have h2 : ∀ᶠ r in 𝓝 a, g r∈B := hg.eventually (ho.mem_nhds hga)
  have H : ∀ᶠ r in 𝓝[>] a, a<r := self_mem_nhdsWithin
  exact (H.and ((h1.and h2).filter_mono nhdsWithin_le_nhds)).exists
private theorem line_sum (a b u v : Pt) (s t ds dt e : ℝ) :
    chordSq a b u v (s+e*ds) (t+e*dt) + chordSq a b u v (s-e*ds) (t-e*dt)
      = 2*chordSq a b u v s t +2*e^2*nzSq (ds • u-dt • v) := by
  simp [chordSq,nzSq,lenSq,smul_eq_mul]
  ring
theorem line_improve (C p q z : ℝ) (a b u v : Pt) {s t : ℝ}
    (hs : s∈Ioo 0 1) (ht : t∈Ioo 0 1) (ds dt : ℝ)
    (hc : ∀ e : ℝ, areaPoly C p q z (s+e*ds) (t+e*dt)=areaPoly C p q z s t)
    (hnz : ds • u-dt • v≠0) :
    ∃ s'∈Ioo 0 1, ∃ t'∈Ioo 0 1,
      areaPoly C p q z s' t'=areaPoly C p q z s t ∧
      chordSq a b u v s t<chordSq a b u v s' t' := by
  let f : ℝ→ℝ×ℝ := fun e=>(s+e*ds,t+e*dt)
  let g : ℝ→ℝ×ℝ := fun e=>(s-e*ds,t-e*dt)
  obtain ⟨e,he,hf,hg⟩:=near_pair (a:=0) (f:=f) (g:=g) (by dsimp [f]; fun_prop) (by dsimp [g]; fun_prop)
    (by simpa [f] using (show (s,t)∈Ioo 0 1 ×ˢ Ioo 0 1 from ⟨hs,ht⟩))
    (by simpa [g] using (show (s,t)∈Ioo 0 1 ×ˢ Ioo 0 1 from ⟨hs,ht⟩))
  have H := line_sum a b u v s t ds dt e
  have hp : 0<2*e^2*nzSq (ds • u-dt • v) := by have := nzSq_pos hnz; positivity
  by_cases hh : chordSq a b u v s t<chordSq a b u v (s+e*ds) (t+e*dt)
  · exact ⟨_,hf.1,_,hf.2,hc e,hh⟩
  · have E := hc (-e)
    simp only [neg_mul,←sub_eq_add_neg] at E
    exact ⟨_,hg.1,_,hg.2,E,by linarith⟩
theorem parallel_relation {a b u v : Pt} (hz : zCoef u v=0) :
    qCoef a b v • u = pCoef a b u • v := by
  change v.1*u.2-v.2*u.1=0 at hz
  ext
  · simp [qCoef,pCoef,det,smul_eq_mul]
    nlinarith [congrArg (fun x : ℝ=>(b.1-a.1)*x) hz]
  · simp [qCoef,pCoef,det,smul_eq_mul]
    nlinarith [congrArg (fun x : ℝ=>(b.2-a.2)*x) hz]
theorem center_diff {a b u v : Pt} (hz : zCoef u v≠0) (s t : ℝ) :
    (a+s • u)-(b+t • v) =
      (s+qCoef a b v/zCoef u v) • u-(t+pCoef a b u/zCoef u v) • v := by
  let p:=pCoef a b u
  let q:=qCoef a b v
  let z:=zCoef u v
  change z≠0 at hz
  have hp : p/z*z=p := div_mul_cancel₀ _ hz
  have hq : q/z*z=q := div_mul_cancel₀ _ hz
  ext
  · change a.1+s*u.1-(b.1+t*v.1)=(s+q/z)*u.1-(t+p/z)*v.1
    apply (mul_right_inj' hz).mp
    have H : (a.1-b.1)*z=q*u.1-p*v.1 := by dsimp [p,q,z,pCoef,qCoef,zCoef,det]; ring
    linear_combination H-u.1*hq+v.1*hp
  · change a.2+s*u.2-(b.2+t*v.2)=(s+q/z)*u.2-(t+p/z)*v.2
    apply (mul_right_inj' hz).mp
    have H : (a.2-b.2)*z=q*u.2-p*v.2 := by dsimp [p,q,z,pCoef,qCoef,zCoef,det]; ring
    linear_combination H-u.2*hq+v.2*hp
theorem len_sub (x y : Pt) : lenSq x y=nzSq (x-y) := by simp [lenSq,nzSq]
theorem center_len {a b u v : Pt} (hz : zCoef u v≠0) (s t : ℝ) :
    chordSq a b u v s t =
      nzSq ((s+qCoef a b v/zCoef u v) • u-(t+pCoef a b u/zCoef u v) • v) := by
  rw [chordSq,len_sub,center_diff hz]
theorem rescale_sum (u v : Pt) (S T r : ℝ) (hr : r≠0) :
    nzSq ((S*r) • u-(T/r) • v) + nzSq ((S/r) • u-(T*r) • v)
      = 2*nzSq (S • u-T • v)+(r-1/r)^2*(S^2*nzSq u+T^2*nzSq v) := by
  simp [lenSq,nzSq,smul_eq_mul]
  field_simp [hr] <;> ring
theorem rescale_area (C p q z s t r : ℝ) (hz : z≠0) (hr : r≠0) :
    areaPoly C p q z ((s+q/z)*r-q/z) ((t+p/z)/r-p/z) = areaPoly C p q z s t ∧
    areaPoly C p q z ((s+q/z)/r-q/z) ((t+p/z)*r-p/z) = areaPoly C p q z s t := by
  constructor <;> unfold areaPoly <;> field_simp [hz,hr] <;> ring
theorem local_improve (C : ℝ) (a b u v : Pt) (hu : u≠0) (hv : v≠0)
    {s t : ℝ} (hs : s∈Ioo 0 1) (ht : t∈Ioo 0 1) :
    ∃ s'∈Ioo 0 1, ∃ t'∈Ioo 0 1,
      areaPoly C (pCoef a b u) (qCoef a b v) (zCoef u v) s' t' =
        areaPoly C (pCoef a b u) (qCoef a b v) (zCoef u v) s t ∧
      chordSq a b u v s t<chordSq a b u v s' t' := by
  let p:=pCoef a b u
  let q:=qCoef a b v
  let z:=zCoef u v
  change ∃ s'∈Ioo 0 1, ∃ t'∈Ioo 0 1, areaPoly C p q z s' t'=areaPoly C p q z s t ∧ _
  by_cases hz : z=0
  · by_cases hp : p=0
    · apply line_improve C p q z a b u v hs ht 1 0
      · intro e; simp [areaPoly,hz,hp]
      · simpa using hu
    by_cases hq : q=0
    · apply line_improve C p q z a b u v hs ht 0 1
      · intro e; simp [areaPoly,hz,hq]
      · simpa using hv
    · apply line_improve C p q z a b u v hs ht q (-p)
      · intro e; simp only [areaPoly,hz,zero_mul,add_zero]; ring
      · have E : q • u=p • v := parallel_relation hz
        intro h
        rw [neg_smul,sub_neg_eq_add,←E,←add_smul] at h
        rcases smul_eq_zero.mp h with H|H
        · exact hq (by linarith)
        · exact hu H
  · let S:=s+q/z
    let T:=t+p/z
    by_cases hT : T=0
    · apply line_improve C p q z a b u v hs ht 1 0
      · intro e
        have E : p+z*t=0 := by
          dsimp [T] at hT
          have H : p/z*z=p := div_mul_cancel₀ _ hz
          linear_combination z*hT-H
        simp only [areaPoly,mul_one,mul_zero,add_zero]
        linear_combination e*E
      · simpa using hu
    · let f : ℝ→ℝ×ℝ := fun r=>(S*r-q/z,T/r-p/z)
      let g : ℝ→ℝ×ℝ := fun r=>(S/r-q/z,T*r-p/z)
      obtain ⟨r,hr,hf,hg⟩:=near_pair (a:=1) (f:=f) (g:=g)
        (by dsimp [f]; fun_prop (disch:=norm_num))
        (by dsimp [g]; fun_prop (disch:=norm_num))
        (by simpa [f,S,T] using (show (s,t)∈Ioo 0 1 ×ˢ Ioo 0 1 from ⟨hs,ht⟩))
        (by simpa [g,S,T] using (show (s,t)∈Ioo 0 1 ×ˢ Ioo 0 1 from ⟨hs,ht⟩))
      have hr0 : 0<r := by linarith
      have hA:=rescale_area C p q z s t r hz hr0.ne'
      have hL0 : chordSq a b u v s t=nzSq (S • u-T • v) := center_len hz s t
      have hL1 : chordSq a b u v (f r).1 (f r).2=nzSq ((S*r) • u-(T/r) • v) := by
        have H:=center_len (a:=a) (b:=b) (u:=u) (v:=v) hz (f r).1 (f r).2
        change chordSq a b u v (f r).1 (f r).2=nzSq (((f r).1+q/z) • u-((f r).2+p/z) • v) at H
        simpa [f] using H
      have hL2 : chordSq a b u v (g r).1 (g r).2=nzSq ((S/r) • u-(T*r) • v) := by
        have H:=center_len (a:=a) (b:=b) (u:=u) (v:=v) hz (g r).1 (g r).2
        change chordSq a b u v (g r).1 (g r).2=nzSq (((g r).1+q/z) • u-((g r).2+p/z) • v) at H
        simpa [g] using H
      have hsum:=rescale_sum u v S T r hr0.ne'
      rw [←hL0,←hL1,←hL2] at hsum
      have h1 : 0<r-1/r := by
        have H : 1/r<1 := (div_lt_one hr0).mpr hr
        linarith
      have hp : 0<(r-1/r)^2*(S^2*nzSq u+T^2*nzSq v) := by
        have H : 0<T^2*nzSq v := mul_pos (sq_pos_of_ne_zero hT) (nzSq_pos hv)
        exact mul_pos (sq_pos_of_pos h1) (add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) (nzSq_nonneg u)) H)
      by_cases hl : chordSq a b u v s t<chordSq a b u v (f r).1 (f r).2
      · exact ⟨_,hf.1,_,hf.2,hA.1,hl⟩
      · exact ⟨_,hg.1,_,hg.2,hA.2,by linarith⟩
end GreedyCut
