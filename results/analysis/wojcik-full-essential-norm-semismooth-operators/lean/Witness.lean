import Derivatives

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open Set Filter Topology Submodule
open scoped InnerProductSpace
namespace Wojcik
variable {𝕜 H E : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable (U V : Submodule 𝕜 H) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]

/-- We choose the third projection to be onto the full orthogonal complement
of U and V; the third norming span lies inside this complement. -/
theorem residual_projection (hUV : U ⟂ V) :
    let Z : Submodule 𝕜 H := Uᗮ ⊓ Vᗮ
    haveI : CompleteSpace Z := (U.isClosed_orthogonal.inter V.isClosed_orthogonal).completeSpace_coe
    residualProj U V=Z.starProjection := by
  let Z : Submodule 𝕜 H := Uᗮ ⊓ Vᗮ
  haveI : CompleteSpace Z := (U.isClosed_orthogonal.inter V.isClosed_orthogonal).completeSpace_coe
  change residualProj U V=Z.starProjection
  ext x
  symm
  apply Z.eq_starProjection_of_mem_of_inner_eq_zero
  · exact ⟨residual_mem_U U V hUV x,residual_mem_V U V hUV x⟩
  · intro w hw
    have h1 := U.inner_right_of_mem_orthogonal (U.starProjection_apply_mem x) hw.1
    have h2 := V.inner_right_of_mem_orthogonal (V.starProjection_apply_mem x) hw.2
    rw [residual_apply,show x-(x-U.starProjection x-V.starProjection x)=U.starProjection x+V.starProjection x by abel,
      inner_add_left,h1,h2,add_zero]

theorem diag_affine (r s t z : ℝ) :
    diag U V (1+z*r) (1+z*s) (1+z*t)=ContinuousLinearMap.id 𝕜 H+
      (algebraMap ℝ 𝕜 z)•diag U V r s t := by
  simp only [diag,map_add,map_one,map_mul,add_smul,mul_smul,one_smul,smul_add,residualProj]
  abel

theorem diag_add (r s t r' s' t' : ℝ) :
    diag U V r s t+diag U V r' s' t'=diag U V (r+r') (s+s') (t+t') := by
  simp only [diag,map_add,add_smul]
  abel

theorem comp_diag_affine (A : H →L[𝕜] E) (r s t z : ℝ) :
    A+(algebraMap ℝ 𝕜 z)•A.comp (diag U V r s t)=
      A.comp (diag U V (1+z*r) (1+z*s) (1+z*t)) := by
  rw [diag_affine,ContinuousLinearMap.comp_add,ContinuousLinearMap.comp_id,ContinuousLinearMap.comp_smul]

theorem comp_diag_add (A : H →L[𝕜] E) (r s t r' s' t' : ℝ) :
    A.comp (diag U V r s t)+A.comp (diag U V r' s' t')=
      A.comp (diag U V (r+r') (s+s') (t+t')) := by
  rw [← diag_add,ContinuousLinearMap.comp_add]

noncomputable def directionB (A : H →L[𝕜] E) : H →L[𝕜] E := A.comp (diag U V 1 (-1) 0)
noncomputable def directionC (A : H →L[𝕜] E) : H →L[𝕜] E := A.comp (diag U V 0 (-1) 1)

theorem directionB_formula (A : H →L[𝕜] E) :
    directionB U V A=A.comp (U.starProjection-V.starProjection) := by
  unfold directionB
  congr 1
  simp [diag,sub_eq_add_neg]

theorem directionC_formula (A : H →L[𝕜] E) :
    directionC U V A=A.comp (residualProj U V-V.starProjection) := by
  unfold directionC
  congr 1
  simp [diag,sub_eq_add_neg,add_comm]

theorem directionB_norm (A : H →L[𝕜] E) (hUV : U ⟂ V)
    (hU : NormingSpace A U) (hV : NormingSpace A V)
    (W : Submodule 𝕜 H) [W.HasOrthogonalProjection] (hW : NormingSpace A W)
    (hWU : W ⟂ U) (hWV : W ⟂ V) (z : ℝ) (hz : |z|<1/2) :
    ‖A+(algebraMap ℝ 𝕜 z)•directionB U V A‖=‖A‖*(1+|z|) := by
  unfold directionB
  rw [comp_diag_affine,diag_composed_norm U V A hUV hU hV W hW hWU hWV]
  simp only [mul_one,mul_neg,← sub_eq_add_neg,mul_zero,add_zero]
  have h1 : 0≤1+z := by have hh := (abs_lt.mp hz).1; linarith
  have h2 : 0≤1-z := by have hh := (abs_lt.mp hz).2; linarith
  rw [abs_of_nonneg h1,abs_of_nonneg h2,abs_one]
  by_cases h : 0≤z
  · rw [max_eq_right (by linarith : 1-z≤1),max_eq_left (by linarith : 1≤1+z),abs_of_nonneg h]
  · have hh : z≤0 := by linarith
    rw [max_eq_left (by linarith : 1≤1-z),max_eq_right (by linarith : 1+z≤1-z),abs_of_nonpos hh]
    ring

theorem directionC_norm (A : H →L[𝕜] E) (hUV : U ⟂ V)
    (hU : NormingSpace A U) (hV : NormingSpace A V)
    (W : Submodule 𝕜 H) [W.HasOrthogonalProjection] (hW : NormingSpace A W)
    (hWU : W ⟂ U) (hWV : W ⟂ V) (z : ℝ) (hz : |z|<1/2) :
    ‖A+(algebraMap ℝ 𝕜 z)•directionC U V A‖=‖A‖*(1+|z|) := by
  unfold directionC
  rw [comp_diag_affine,diag_composed_norm U V A hUV hU hV W hW hWU hWV]
  simp only [mul_one,mul_neg,← sub_eq_add_neg,mul_zero,add_zero]
  have h1 : 0≤1+z := by have hh := (abs_lt.mp hz).1; linarith
  have h2 : 0≤1-z := by have hh := (abs_lt.mp hz).2; linarith
  rw [abs_of_nonneg h1,abs_of_nonneg h2,abs_one]
  by_cases h : 0≤z
  · rw [max_eq_right (by linarith : 1-z≤1+z),max_eq_right (by linarith : 1≤1+z),abs_of_nonneg h]
  · have hh : z≤0 := by linarith
    rw [max_eq_left (by linarith : 1+z≤1-z),max_eq_right (by linarith : 1≤1-z),abs_of_nonpos hh]
    ring

theorem direction_sum_norm (A : H →L[𝕜] E) (hUV : U ⟂ V)
    (hU : NormingSpace A U) (hV : NormingSpace A V)
    (W : Submodule 𝕜 H) [W.HasOrthogonalProjection] (hW : NormingSpace A W)
    (hWU : W ⟂ U) (hWV : W ⟂ V) (z : ℝ) (hz : |z|<1/2) :
    ‖A+(algebraMap ℝ 𝕜 z)•(directionB U V A+directionC U V A)‖=
      if 0≤z then ‖A‖*(1+z) else ‖A‖*(1-2*z) := by
  unfold directionB directionC
  rw [comp_diag_add]
  norm_num only [add_zero,zero_add,show (-1:ℝ)+(-1)=-2 by norm_num]
  rw [comp_diag_affine,diag_composed_norm U V A hUV hU hV W hW hWU hWV]
  simp only [mul_one,mul_neg,← sub_eq_add_neg]
  rw [mul_comm z 2]
  have h1 : 0≤1+z := by have hh := (abs_lt.mp hz).1; linarith
  have h2 : 0≤1-2*z := by have hh := (abs_lt.mp hz).2; linarith
  rw [abs_of_nonneg h1,abs_of_nonneg h2]
  by_cases h : 0≤z
  · rw [if_pos h,max_eq_right (by linarith : 1-2*z≤1+z),max_self]
  · rw [if_neg h,max_eq_left (by linarith : 1+z≤1-2*z),max_eq_right (by linarith : 1+z≤1-2*z)]

theorem norming_directions (A : H →L[𝕜] E) (hA : FullEssential A) (hnz : A≠0) :
    ∃ B C : H →L[𝕜] E,
      (∀ z : ℝ, |z|<1/2→‖A+(algebraMap ℝ 𝕜 z)•B‖=‖A‖*(1+|z|)) ∧
      (∀ z : ℝ, |z|<1/2→‖A+(algebraMap ℝ 𝕜 z)•C‖=‖A‖*(1+|z|)) ∧
      (∀ z : ℝ, |z|<1/2→‖A+(algebraMap ℝ 𝕜 z)•(B+C)‖=
        if 0≤z then ‖A‖*(1+z) else ‖A‖*(1-2*z)) := by
  let U := normingSpan A hA hnz 0
  let V := normingSpan A hA hnz 1
  let W := normingSpan A hA hnz 2
  haveI : CompleteSpace U := normingSpan_complete A hA hnz 0
  haveI : CompleteSpace V := normingSpan_complete A hA hnz 1
  haveI : CompleteSpace W := normingSpan_complete A hA hnz 2
  have hUV : U ⟂ V := normingSpan_ortho A hA hnz 0 1 (by decide) (by decide) (by decide)
  have hWU : W ⟂ U := normingSpan_ortho A hA hnz 2 0 (by decide) (by decide) (by decide)
  have hWV : W ⟂ V := normingSpan_ortho A hA hnz 2 1 (by decide) (by decide) (by decide)
  have hU : NormingSpace A U := normingSpan_is_norming A hA hnz 0
  have hV : NormingSpace A V := normingSpan_is_norming A hA hnz 1
  have hW : NormingSpace A W := normingSpan_is_norming A hA hnz 2
  exact ⟨directionB U V A,directionC U V A,
    directionB_norm U V A hUV hU hV W hW hWU hWV,
    directionC_norm U V A hUV hU hV W hW hWU hWV,
    direction_sum_norm U V A hUV hU hV W hW hWU hWV⟩

theorem exact_norming_derivatives (A : H →L[𝕜] E) (hA : FullEssential A) (hnz : A≠0) :
    ∃ B C : H →L[𝕜] E, rho 𝕜 A B=0 ∧ rho 𝕜 A C=0 ∧ rho 𝕜 A (B+C)= -(‖A‖^2)/2 := by
  obtain ⟨B,C,hB,hC,hBC⟩:=norming_directions A hA hnz
  have hpos (D : H →L[𝕜] E) (hn : ∀ z, |z|<1/2→‖A+(algebraMap ℝ 𝕜 z)•D‖=‖A‖*(1+|z|)) :
      rawPlus 𝕜 A D=‖A‖ := by
    apply rawPlus_linear_branch 𝕜 A D (1/2) ‖A‖ (by norm_num)
    intro z hz hε
    rw [hn z (by rw [abs_of_pos hz]; exact hε),abs_of_pos hz]
    ring
  have hneg (D : H →L[𝕜] E) (hn : ∀ z, |z|<1/2→‖A+(algebraMap ℝ 𝕜 z)•D‖=‖A‖*(1+|z|)) :
      rawMinus 𝕜 A D= -‖A‖ := by
    apply rawMinus_linear_branch 𝕜 A D (1/2) (-‖A‖) (by norm_num)
    intro z hε hz
    rw [hn z (by rw [abs_of_neg hz]; linarith),abs_of_neg hz]
    ring
  have hspos : rawPlus 𝕜 A (B+C)=‖A‖ := by
    apply rawPlus_linear_branch 𝕜 A _ (1/2) ‖A‖ (by norm_num)
    intro z hz hε
    rw [hBC z (by rw [abs_of_pos hz]; exact hε),if_pos hz.le]
    ring
  have hsneg : rawMinus 𝕜 A (B+C)= -2*‖A‖ := by
    apply rawMinus_linear_branch 𝕜 A _ (1/2) (-2*‖A‖) (by norm_num)
    intro z hε hz
    rw [hBC z (by rw [abs_of_neg hz]; linarith),if_neg (by linarith : ¬0≤z)]
    ring
  refine ⟨B,C,?_,?_,?_⟩
  · unfold rho rhoPlus rhoMinus; rw [hpos B hB,hneg B hB]; ring
  · unfold rho rhoPlus rhoMinus; rw [hpos C hC,hneg C hC]; ring
  · unfold rho rhoPlus rhoMinus; rw [hspos,hsneg]; ring

/-- The nonzero part of the frozen note, on actual bounded operators and
the literally defined Wójcik norm derivatives. -/
theorem nonzero_full_essential_not_semismooth (A : H →L[𝕜] E)
    (hA : essentialNorm A=‖A‖) (hnz : A≠0) :
    ¬SemiSmooth 𝕜 A := by
  intro h
  obtain ⟨B,C,hB,hC,hBC⟩:=exact_norming_derivatives A (fullEssential_iff A |>.mpr hA) hnz
  have hAdd := h B C
  rw [hB,hC,hBC] at hAdd
  have hp := norm_pos_iff.mpr hnz
  nlinarith

theorem full_essential_semismooth_iff_zero (A : H →L[𝕜] E)
    (hA : essentialNorm A=‖A‖) : SemiSmooth 𝕜 A↔A=0 := by
  constructor
  · intro h
    by_contra hn
    exact nonzero_full_essential_not_semismooth A hA hn h
  · intro h
    subst A
    exact zero_semismooth 𝕜

theorem zero_full_essential_semismooth :
    essentialNorm (0 : H →L[𝕜] E)=‖(0 : H →L[𝕜] E)‖ ∧
      SemiSmooth 𝕜 (0 : H →L[𝕜] E) :=
  ⟨(fullEssential_iff _).mp zero_fullEssential,zero_semismooth 𝕜⟩

end Wojcik

