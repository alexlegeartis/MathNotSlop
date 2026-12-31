import SupportBody
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Normed.Group.Bounded
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 60000
namespace Baz
open Set Filter Metric
open scoped Topology InnerProductSpace
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F]

lemma scaled_fderiv {f : F→ℝ} (hf : ContDiff ℝ 2 f) (a : ℝ) (x : F) :
    fderiv ℝ (fun y=>f (a • y)) x=a • fderiv ℝ f (a • x) := by
  have hh := (hf.differentiable (by norm_num) (a • x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul a)
  change HasFDerivAt (fun y=>f (a • y)) _ x at hh
  rw [hh.fderiv]
  ext y
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,map_smul]

lemma scaled_d2 {f : F→ℝ} (hf : ContDiff ℝ 2 f) (a : ℝ) (x : F) :
    D2 (fun y=>f (a • y)) x=(a*a) • D2 f (a • x) := by
  have he : fderiv ℝ (fun y=>f (a • y))=(fun y=>a • fderiv ℝ f (a • y)) := funext (scaled_fderiv hf a)
  have hh := ((hf.contDiffAt (x:=a • x)).fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have h1 := (hh.hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul a)).const_smul a
  change HasFDerivAt (fun y=>a • fderiv ℝ f (a • y)) _ x at h1
  unfold D2
  rw [he,h1.fderiv]
  ext y z
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,map_smul,smul_eq_mul]
  ring

set_option maxHeartbeats 600000 in
lemma compact_jet_bounds {f : F→ℝ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    ∃ M : ℝ, 1≤M ∧ (∀ x, ‖fderiv ℝ f x‖≤M) ∧ (∀ x, ‖D2 f x‖≤M) := by
  letI : NormedAddCommGroup (F→L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (F→L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup (F→L[ℝ] F→L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (F→L[ℝ] F→L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  have hf1 : Continuous (fderiv ℝ f) :=
    (hf.fderiv_right (m:=1) (by norm_num)).continuous
  have hf2 : Continuous (D2 f) :=
    ((hf.fderiv_right (m:=1) (by norm_num)).fderiv_right (m:=0) (by norm_num)).continuous
  have hfc1 : HasCompactSupport (fderiv ℝ f) := hfc.fderiv ℝ
  have hfc2 : HasCompactSupport (D2 f) := hfc1.fderiv ℝ
  obtain ⟨A,hA⟩ := hfc1.exists_bound_of_continuous hf1
  obtain ⟨B,hB⟩ := hfc2.exists_bound_of_continuous hf2
  let M := max 1 (max A B)
  have hM : 1≤M := le_max_left _ _
  have hAM : A≤M := (le_max_left A B).trans (le_max_right 1 _)
  have hBM : B≤M := (le_max_right A B).trans (le_max_right 1 _)
  exact ⟨M,hM,fun x=>(hA x).trans hAM,fun x=>(hB x).trans hBM⟩

lemma unit_bump : ∃ f : F→ℝ, ContDiff ℝ 2 f ∧ HasCompactSupport f ∧
    (∀ w, ‖w‖≤1 → f w=1) ∧ (∀ w, 2≤‖w‖ → f w=0) ∧ (∀ w, |f w|≤1) := by
  let g : ContDiffBump (0:F) := ⟨1,2,by norm_num,by norm_num⟩
  refine ⟨g,g.contDiff,g.hasCompactSupport,?_,?_,?_⟩
  · intro w hw
    exact g.one_of_mem_closedBall (by rwa [mem_closedBall,dist_zero_right])
  · intro w hw
    by_contra hn
    have hh : w∈Function.support g := hn
    rw [g.support_eq,mem_ball,dist_zero_right] at hh
    change ‖w‖<2 at hh
    linarith
  · intro w
    rw [abs_of_nonneg g.nonneg]
    exact g.le_one

/-- The generic scaled cutoff is provided by smooth Euclidean bumps and
compactness; all scaling constants follow from the actual derivatives. -/
theorem bumpPrior : BumpPrior F := by
  letI : NormedAddCommGroup (F→L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (F→L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup (F→L[ℝ] F→L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (F→L[ℝ] F→L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  obtain ⟨f,hf,hfc,hone,hzero,hval⟩ := unit_bump (F:=F)
  obtain ⟨M,hM,hA,hB⟩ := compact_jet_bounds hf hfc
  refine ⟨M,hM,?_⟩
  intro b hb
  let χ := fun w : F=>f (b⁻¹ • w)
  have hχ : ContDiff ℝ 2 χ := hf.comp (contDiff_const.smul contDiff_id)
  refine ⟨χ,hχ,?_,?_,?_⟩
  · intro w hw
    apply hone
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hb.le),←div_eq_inv_mul]
    exact (div_le_one hb).mpr hw
  · intro w hw
    apply hzero
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hb.le),←div_eq_inv_mul]
    exact (le_div_iff₀ hb).mpr hw
  · intro w
    refine ⟨hval _,?_,?_⟩
    · change ‖fderiv ℝ (fun y=>f (b⁻¹ • y)) w‖≤M/b
      rw [scaled_fderiv hf,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hb.le),div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (hA _) (inv_nonneg.mpr hb.le)
    · change ‖D2 (fun y=>f (b⁻¹ • y)) w‖≤M/b^2
      rw [scaled_d2 hf,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      have hh := mul_le_mul_of_nonneg_left (hB (b⁻¹ • w))
        (show 0≤b⁻¹*b⁻¹ by positivity)
      calc
        (b⁻¹*b⁻¹)*‖D2 f (b⁻¹ • w)‖≤(b⁻¹*b⁻¹)*M := hh
        _=M/b^2 := by field_simp [hb.ne']

end Baz
