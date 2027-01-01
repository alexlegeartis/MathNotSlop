import Basic
namespace BM
open Set MeasureTheory Metric
open scoped RealInnerProductSpace ENNReal
noncomputable section

variable {V:Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def vol (K:Set V) : ℝ := (volume:Measure V).real K
def center (K:Set V) : V := (vol K)⁻¹ • (∫ x in K,x ∂volume)

theorem volume_pos (K:Set V) (hK:IsCompact K) (hi:(interior K).Nonempty) : 0<vol K := by
  have hp:0<(volume:Measure V) K:=(isOpen_interior.measure_pos volume hi).trans_le (measure_mono interior_subset)
  exact ENNReal.toReal_pos hp.ne' hK.measure_lt_top.ne

def symCap (K:Set V) (u:V) (a:ℝ) : Set V :=
  cap K u a ∪ planeReflect u a '' cap K u a

theorem cap_compact (K:Set V) (hK:IsCompact K) (u:V) (a:ℝ) :
    IsCompact (cap K u a) := by
  exact hK.inter_right (isClosed_le continuous_const (innerSL ℝ u).continuous)

theorem symCap_compact (K:Set V) (hK:IsCompact K) (u:V) (a:ℝ) :
    IsCompact (symCap K u a) :=
  (cap_compact K hK u a).union ((cap_compact K hK u a).image (planeReflect_cont u a))

theorem symCap_subset {K:Set V} {u:V} {a:ℝ} (hf:folds K u a) : symCap K u a⊆K :=
  union_subset (fun _ hx=>hx.1) hf

theorem symCap_invariant (K:Set V) (u:V) (a:ℝ) (hu:‖u‖=1) :
    planeReflect u a '' symCap K u a = symCap K u a := by
  rw [symCap,image_union,image_image]
  have he:(fun x=>planeReflect u a (planeReflect u a x))=id:=funext fun x=>planeReflect_sq u x a hu
  rw [he,image_id,union_comm]

theorem outside_below {K:Set V} {u:V} {a:ℝ} {x:V} (hx:x∈K\symCap K u a) :
    ⟪u,x⟫<a := by
  by_contra! h
  exact hx.2 (Or.inl ⟨hx.1,h⟩)

def reflectHomeo (u:V) (a:ℝ) (hu:‖u‖=1) : V ≃ₜ V :=
  { toFun := planeReflect u a
    invFun := planeReflect u a
    left_inv := fun x=>planeReflect_sq u x a hu
    right_inv := fun x=>planeReflect_sq u x a hu
    continuous_toFun := planeReflect_cont u a
    continuous_invFun := planeReflect_cont u a }

theorem planeReflect_pres (u:V) (a:ℝ) :
    MeasurePreserving (planeReflect u a) (volume:Measure V) volume :=
  (measurePreserving_add_right volume ((2*a)•u)).comp (refIso u).measurePreserving

theorem reflect_measEmbedding (u:V) (a:ℝ) (hu:‖u‖=1) :
    MeasurableEmbedding (planeReflect u a) := (reflectHomeo u a hu).toMeasurableEquiv.measurableEmbedding

theorem integral_symCap (K:Set V) (u:V) (a:ℝ) (hu:‖u‖=1) (f:V→ℝ) :
    (∫ x in symCap K u a,f (planeReflect u a x) ∂volume) =
    ∫ x in symCap K u a,f x ∂volume := by
  have h:=(planeReflect_pres u a).setIntegral_image_emb (reflect_measEmbedding u a hu) f (symCap K u a)
  rw [symCap_invariant K u a hu] at h
  exact h.symm

theorem gap_cont (u:V) (a:ℝ) : Continuous (fun x:V=>a-⟪u,x⟫) :=
  continuous_const.sub (innerSL ℝ u).continuous

theorem integral_gap_Ω (K:Set V) (hK:IsCompact K) (u:V) (a:ℝ) (hu:‖u‖=1) :
    ∫ x in symCap K u a,a-⟪u,x⟫ ∂volume=0 := by
  have h:=integral_symCap K u a hu (fun x=>a-⟪u,x⟫)
  simp only [planeReflect_coord u _ a hu] at h
  have he:(fun x:V=>a-(2*a-⟪u,x⟫))=fun x=>-(a-⟪u,x⟫):=by funext x; ring
  rw [he,integral_neg] at h
  linarith

theorem integral_coord (K:Set V) (hK:IsCompact K) (u:V) :
    (∫ x in K,⟪u,x⟫ ∂volume)=⟪u,∫ x in K,x ∂volume⟫ :=
  (innerSL ℝ u).integral_comp_comm (continuous_id.continuousOn.integrableOn_compact hK)

theorem integral_gap_K (K:Set V) (hK:IsCompact K) (u:V) (a:ℝ)
    (hmean: (∫ x in K,x ∂volume)=0) :
    (∫ x in K,a-⟪u,x⟫ ∂volume)=a*vol K := by
  have hc:IntegrableOn (fun _:V=>a) K volume:=(continuous_const).continuousOn.integrableOn_compact hK
  have hi:IntegrableOn (fun x:V=>⟪u,x⟫) K volume:=(innerSL ℝ u).continuous.continuousOn.integrableOn_compact hK
  rw [integral_sub hc hi,setIntegral_const,integral_coord K hK u,hmean,inner_zero_right,
    sub_zero,smul_eq_mul,vol,mul_comm]

/-- The nonnegative centroid gap remaining after the symmetric cap is removed.
This is the identity from Brasco–Magnanini Proposition 2.3. -/
theorem gap_remainder (K:Set V) (hK:IsCompact K) (u:V) (a:ℝ)
    (hu:‖u‖=1) (hf:folds K u a) (hmean: (∫ x in K,x ∂volume)=0) :
    (∫ x in K\symCap K u a,a-⟪u,x⟫ ∂volume)=a*vol K := by
  rw [setIntegral_sdiff (symCap_compact K hK u a).isClosed.measurableSet
    ((gap_cont u a).continuousOn.integrableOn_compact hK) (symCap_subset hf),
    integral_gap_Ω K hK u a hu,sub_zero,integral_gap_K K hK u a hmean]

theorem admissible_nonneg (K:Set V) (hK:IsCompact K) (hi:(interior K).Nonempty)
    (u:V) (a:ℝ) (hu:‖u‖=1) (hf:folds K u a) (hmean:(∫x in K,x∂volume)=0) : 0≤a := by
  have h : 0≤∫ x in K\symCap K u a,a-⟪u,x⟫ ∂volume :=
    setIntegral_nonneg ((hK.isClosed.measurableSet).diff (symCap_compact K hK u a).isClosed.measurableSet)
      (fun x hx=>sub_nonneg.mpr (outside_below hx).le)
  rw [gap_remainder K hK u a hu hf hmean] at h
  exact nonneg_of_mul_nonneg_left h (volume_pos K hK hi)

theorem fold_difference (K:Set V) (hK:IsCompact K) (u:V) (a:ℝ)
    (hu:‖u‖=1) (hf:folds K u a) (hmean:(∫x in K,x∂volume)=0)
    (f:V→ℝ) (hlip:LipschitzWith 1 f) :
    |(∫ x in K,f (planeReflect u a x)-f x ∂volume)|≤2*(a*vol K) := by
  let S:=symCap K u a
  let D:=K\S
  let g:V→ℝ:=fun x=>f (planeReflect u a x)-f x
  have hg:Continuous g:=(hlip.continuous.comp (planeReflect_cont u a)).sub hlip.continuous
  have hscomp:IsCompact S:=symCap_compact K hK u a
  have hs:MeasurableSet S:=hscomp.isClosed.measurableSet
  have hd:MeasurableSet D:=hK.isClosed.measurableSet.diff hs
  have hsub:S⊆K:=symCap_subset hf
  have hI:IntegrableOn g K volume:=hg.continuousOn.integrableOn_compact hK
  have hzero:(∫ x in S,g x∂volume)=0:=by
    unfold g
    have hi:IntegrableOn (fun x=>f (planeReflect u a x)) S volume:=
      (hlip.continuous.comp (planeReflect_cont u a)).continuousOn.integrableOn_compact hscomp
    have hj:IntegrableOn f S volume:=hlip.continuous.continuousOn.integrableOn_compact hscomp
    rw [integral_sub hi hj]
    change (∫ x in symCap K u a,f (planeReflect u a x)∂volume)-(∫ x in symCap K u a,f x∂volume)=0
    rw [integral_symCap K u a hu f,sub_self]
  have hsplit:(∫ x in D,g x∂volume)=∫x in K,g x∂volume:=by
    rw [setIntegral_sdiff hs hI hsub,hzero,sub_zero]
  have hbound(x:V)(hx:x∈D):‖g x‖≤2*(a-⟪u,x⟫):=by
    have hh:=hlip.dist_le_mul (planeReflect u a x) x
    rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm,Real.norm_eq_abs,planeReflect_dist u x a hu,
      abs_of_nonneg (sub_nonneg.mpr (outside_below hx).le)] at hh
    exact hh
  have hn:IntegrableOn (fun x=>‖g x‖) K volume:=hI.norm
  have hboundI:∫x in D,‖g x‖∂volume ≤ ∫x in D,2*(a-⟪u,x⟫)∂volume:=
    setIntegral_mono_on (hn.mono_set sdiff_subset)
      (((continuous_const:Continuous (fun _:V=>(2:ℝ))).mul (gap_cont u a)).continuousOn.integrableOn_compact hK |>.mono_set sdiff_subset) hd hbound
  calc
    |(∫ x in K,f (planeReflect u a x)-f x ∂volume)| = ‖∫x in D,g x∂volume‖ := by rw [Real.norm_eq_abs,hsplit]
    _ ≤ ∫x in D,‖g x‖∂volume:=norm_integral_le_integral_norm _
    _ ≤ _ := hboundI
    _ = _ := by rw [integral_const_mul,gap_remainder K hK u a hu hf hmean]

/-- Bound for the linear reflection at the centered body's origin,
using the symmetric-cap cancellation and a translation by 2a u. -/
theorem reflection_difference (K:Set V) (hK:IsCompact K) (hi:(interior K).Nonempty) (u:V) (a:ℝ)
    (hu:‖u‖=1) (hf:folds K u a) (hmean:(∫x in K,x∂volume)=0)
    (f:V→ℝ) (hlip:LipschitzWith 1 f) :
    |(∫ x in K,f (R u x)-f x ∂volume)|≤4*(a*vol K) := by
  have ha:=admissible_nonneg K hK hi u a hu hf hmean
  let g:V→ℝ:=fun x=>f (R u x)-f (planeReflect u a x)
  let h:V→ℝ:=fun x=>f (planeReflect u a x)-f x
  have hg:IntegrableOn g K volume:=((hlip.continuous.comp (R u).continuous).sub
    (hlip.continuous.comp (planeReflect_cont u a))).continuousOn.integrableOn_compact hK
  have hh:IntegrableOn h K volume:=((hlip.continuous.comp (planeReflect_cont u a)).sub
    hlip.continuous).continuousOn.integrableOn_compact hK
  have hp : (fun x:V=>f (R u x)-f x)=fun x=>g x+h x := by funext x; simp [g,h]
  have hb (x:V):‖g x‖≤2*a:=by
    have hdist:=hlip.dist_le_mul (R u x) (planeReflect u a x)
    rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm,Real.norm_eq_abs] at hdist
    have he:‖R u x-planeReflect u a x‖=2*a:=by
      simp only [planeReflect,sub_add_cancel_left,norm_neg,norm_smul,Real.norm_eq_abs,hu,mul_one,
        abs_of_nonneg (by positivity:0≤2*a)]
    exact hdist.trans_eq he
  have hgB:‖∫x in K,g x∂volume‖≤2*a*vol K:=
    norm_setIntegral_le_of_norm_le_const_ae hK.measure_lt_top (Filter.Eventually.of_forall hb)
  rw [hp,integral_add hg hh,←Real.norm_eq_abs]
  calc
    ‖(∫x in K,g x∂volume)+(∫x in K,h x∂volume)‖≤‖∫x in K,g x∂volume‖+‖∫x in K,h x∂volume‖:=norm_add_le _ _
    _ ≤ 2*a*vol K+2*(a*vol K):=add_le_add hgB (by simpa [Real.norm_eq_abs,h] using fold_difference K hK u a hu hf hmean f hlip)
    _ = _ := by ring

end
end BM
