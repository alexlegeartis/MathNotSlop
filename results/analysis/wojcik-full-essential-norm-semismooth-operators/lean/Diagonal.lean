import Norming

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open Set Filter Topology Submodule
open scoped InnerProductSpace
namespace Wojcik

variable {𝕜 H E : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable (U V : Submodule 𝕜 H) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]

noncomputable def residualProj : H →L[𝕜] H :=
  ContinuousLinearMap.id 𝕜 H - U.starProjection - V.starProjection

theorem residual_apply (x : H) :
    residualProj U V x=x-U.starProjection x-V.starProjection x := rfl

theorem residual_mem_U (h : U ⟂ V) (x : H) : residualProj U V x∈Uᗮ := by
  rw [residual_apply]
  exact sub_mem (U.sub_starProjection_mem_orthogonal x) (h.symm (V.starProjection_apply_mem x))

theorem residual_mem_V (h : U ⟂ V) (x : H) : residualProj U V x∈Vᗮ := by
  rw [residual_apply,show x-U.starProjection x-V.starProjection x=
    x-V.starProjection x-U.starProjection x by abel]
  exact sub_mem (V.sub_starProjection_mem_orthogonal x) (h (U.starProjection_apply_mem x))

theorem residual_on_U (h : U ⟂ V) {x : H} (hx : x∈U) : residualProj U V x=0 := by
  rw [residual_apply,U.starProjection_eq_self_iff.mpr hx,V.starProjection_apply_eq_zero_iff.mpr (h hx),sub_self,sub_zero]

theorem residual_on_V (h : U ⟂ V) {x : H} (hx : x∈V) : residualProj U V x=0 := by
  rw [residual_apply,V.starProjection_eq_self_iff.mpr hx,U.starProjection_apply_eq_zero_iff.mpr (h.symm hx),sub_zero,sub_self]

theorem residual_on_perp {x : H} (hxU : x∈Uᗮ) (hxV : x∈Vᗮ) : residualProj U V x=x := by
  rw [residual_apply,U.starProjection_apply_eq_zero_iff.mpr hxU,V.starProjection_apply_eq_zero_iff.mpr hxV,sub_zero,sub_zero]

theorem decompose (x : H) : U.starProjection x+V.starProjection x+residualProj U V x=x := by
  rw [residual_apply]; abel

theorem orthog_components (h : U ⟂ V) (x : H) :
    inner 𝕜 (U.starProjection x) (V.starProjection x)=0 ∧
    inner 𝕜 (U.starProjection x) (residualProj U V x)=0 ∧
    inner 𝕜 (V.starProjection x) (residualProj U V x)=0 :=
  ⟨h.inner_eq (U.starProjection_apply_mem x) (V.starProjection_apply_mem x),
    U.inner_right_of_mem_orthogonal (U.starProjection_apply_mem x) (residual_mem_U U V h x),
    V.inner_right_of_mem_orthogonal (V.starProjection_apply_mem x) (residual_mem_V U V h x)⟩

theorem triple_pythagoras {x y z : H} (hxy : inner 𝕜 x y=0)
    (hxz : inner 𝕜 x z=0) (hyz : inner 𝕜 y z=0) :
    ‖x+y+z‖^2=‖x‖^2+‖y‖^2+‖z‖^2 := by
  have h : inner 𝕜 (x+y) z=0 := by simp [inner_add_left,hxz,hyz]
  simp only [pow_two]
  rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h,
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hxy]

theorem decompose_norm_sq (h : U ⟂ V) (x : H) :
    ‖x‖^2=‖U.starProjection x‖^2+‖V.starProjection x‖^2+‖residualProj U V x‖^2 := by
  obtain ⟨h1,h2,h3⟩ := orthog_components U V h x
  have hh := triple_pythagoras h1 h2 h3
  rw [decompose U V x] at hh
  exact hh

noncomputable def diag (r s t : ℝ) : H →L[𝕜] H :=
  (algebraMap ℝ 𝕜 r) • U.starProjection +
  (algebraMap ℝ 𝕜 s) • V.starProjection +
  (algebraMap ℝ 𝕜 t) • residualProj U V

theorem diag_apply (r s t : ℝ) (x : H) :
    diag U V r s t x=(algebraMap ℝ 𝕜 r) • U.starProjection x+
      (algebraMap ℝ 𝕜 s) • V.starProjection x+
      (algebraMap ℝ 𝕜 t) • residualProj U V x := rfl

theorem diag_on_U (h : U ⟂ V) (r s t : ℝ) {x : H} (hx : x∈U) :
    diag U V r s t x=(algebraMap ℝ 𝕜 r)•x := by
  rw [diag_apply,U.starProjection_eq_self_iff.mpr hx,V.starProjection_apply_eq_zero_iff.mpr (h hx),
    residual_on_U U V h hx]
  simp

theorem diag_on_V (h : U ⟂ V) (r s t : ℝ) {x : H} (hx : x∈V) :
    diag U V r s t x=(algebraMap ℝ 𝕜 s)•x := by
  rw [diag_apply,V.starProjection_eq_self_iff.mpr hx,U.starProjection_apply_eq_zero_iff.mpr (h.symm hx),
    residual_on_V U V h hx]
  simp

theorem diag_on_perp (r s t : ℝ) {x : H} (hxU : x∈Uᗮ) (hxV : x∈Vᗮ) :
    diag U V r s t x=(algebraMap ℝ 𝕜 t)•x := by
  rw [diag_apply,U.starProjection_apply_eq_zero_iff.mpr hxU,V.starProjection_apply_eq_zero_iff.mpr hxV,
    residual_on_perp U V hxU hxV]
  simp

theorem diag_norm_sq (h : U ⟂ V) (r s t : ℝ) (x : H) :
    ‖diag U V r s t x‖^2=(|r| *‖U.starProjection x‖)^2+
      (|s| *‖V.starProjection x‖)^2+(|t| *‖residualProj U V x‖)^2 := by
  obtain ⟨h1,h2,h3⟩ := orthog_components U V h x
  rw [diag_apply]
  rw [triple_pythagoras (𝕜:=𝕜)
    (x:=(algebraMap ℝ 𝕜 r)•U.starProjection x) (y:=(algebraMap ℝ 𝕜 s)•V.starProjection x)
    (z:=(algebraMap ℝ 𝕜 t)•residualProj U V x)]
  · simp only [norm_smul,norm_algebraMap',Real.norm_eq_abs]
  all_goals simp [inner_smul_left,inner_smul_right,h1,h2,h3]

theorem diag_norm_bound (h : U ⟂ V) (r s t M : ℝ) (hr : |r|≤M) (hs : |s|≤M) (ht : |t|≤M) :
    ‖diag U V r s t‖≤M := by
  have hM : 0≤M := (abs_nonneg r).trans hr
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro x
  apply le_of_sq_le_sq _ (mul_nonneg hM (norm_nonneg x))
  rw [diag_norm_sq U V h]
  have h1 := (sq_le_sq₀ (mul_nonneg (abs_nonneg r) (norm_nonneg (U.starProjection x)))
    (mul_nonneg hM (norm_nonneg (U.starProjection x)))).mpr
      (mul_le_mul_of_nonneg_right hr (norm_nonneg (U.starProjection x)))
  have h2 := (sq_le_sq₀ (mul_nonneg (abs_nonneg s) (norm_nonneg (V.starProjection x)))
    (mul_nonneg hM (norm_nonneg (V.starProjection x)))).mpr
      (mul_le_mul_of_nonneg_right hs (norm_nonneg (V.starProjection x)))
  have h3 := (sq_le_sq₀ (mul_nonneg (abs_nonneg t) (norm_nonneg (residualProj U V x)))
    (mul_nonneg hM (norm_nonneg (residualProj U V x)))).mpr
      (mul_le_mul_of_nonneg_right ht (norm_nonneg (residualProj U V x)))
  have hh := decompose_norm_sq U V h x
  rw [show (M*‖x‖)^2=M^2*‖x‖^2 by ring,hh]
  nlinarith [h1,h2,h3]

theorem norming_scaled_lower (A : H →L[𝕜] E) (D : H →L[𝕜] H) (W : Submodule 𝕜 H)
    [W.HasOrthogonalProjection] (hW : NormingSpace A W)
    (r : ℝ) (hD : ∀ x∈W, D x=(algebraMap ℝ 𝕜 r)•x) :
    |r| *‖A‖≤‖A.comp D‖ := by
  have he : (A.comp D).comp W.starProjection=(algebraMap ℝ 𝕜 r)•(A.comp W.starProjection) := by
    ext x
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,
      hD _ (W.starProjection_apply_mem x),map_smul]
  have hA := normingSpace_proj_norm A W hW
  have hN : ‖(A.comp D).comp W.starProjection‖=|r| *‖A‖ := by
    rw [he,norm_smul,norm_algebraMap',Real.norm_eq_abs,hA]
  rw [← hN]
  exact ((A.comp D).opNorm_comp_le W.starProjection).trans (by
    have hh := W.starProjection_norm_le
    nlinarith [norm_nonneg (A.comp D),norm_nonneg W.starProjection])

theorem diag_composed_norm (A : H →L[𝕜] E) (h : U ⟂ V)
    (hU : NormingSpace A U) (hV : NormingSpace A V)
    (W : Submodule 𝕜 H) [W.HasOrthogonalProjection] (hW : NormingSpace A W)
    (hWU : W ⟂ U) (hWV : W ⟂ V) (r s t : ℝ) :
    ‖A.comp (diag U V r s t)‖=‖A‖*max |r| (max |s| |t|) := by
  let M := max |r| (max |s| |t|)
  have hr : |r|≤M := le_max_left _ _
  have hs : |s|≤M := (le_max_left _ _).trans (le_max_right _ _)
  have ht : |t|≤M := (le_max_right _ _).trans (le_max_right _ _)
  apply le_antisymm
  · exact (A.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left (diag_norm_bound U V h r s t M hr hs ht) (norm_nonneg A))
  · have h1 := norming_scaled_lower A (diag U V r s t) U hU r (fun x hx=>diag_on_U U V h r s t hx)
    have h2 := norming_scaled_lower A (diag U V r s t) V hV s (fun x hx=>diag_on_V U V h r s t hx)
    have h3 := norming_scaled_lower A (diag U V r s t) W hW t (fun x hx=>diag_on_perp U V r s t (hWU hx) (hWV hx))
    change ‖A‖*M≤_
    by_cases h0 : max |s| |t|≤|r|
    · rw [show M=|r| from max_eq_left h0,mul_comm]
      exact h1
    · have h0' : |r|≤max |s| |t| := by linarith
      rw [show M=max |s| |t| from max_eq_right h0']
      by_cases hst : |t|≤|s|
      · rw [max_eq_left hst,mul_comm]; exact h2
      · rw [max_eq_right (by linarith : |s|≤|t|),mul_comm]; exact h3

end Wojcik

