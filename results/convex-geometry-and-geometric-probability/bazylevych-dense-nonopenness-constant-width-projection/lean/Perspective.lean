import HomLift
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
namespace Baz
open Set Filter Metric
open scoped Topology InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def zmap (L : E→L[ℝ] ℝ) (x : E) : E := (L x)⁻¹ • x
noncomputable def zderiv (L : E→L[ℝ] ℝ) (x : E) : E→L[ℝ] E :=
  (L x)⁻¹ • (ContinuousLinearMap.id ℝ E) + ((-(L x ^ 2)⁻¹) • L).smulRight x

lemma z_hasDeriv (L : E→L[ℝ] ℝ) (x : E) (h : L x≠0) :
    HasFDerivAt (zmap L) (zderiv L x) x := by
  have hi := (hasDerivAt_inv h).comp_hasFDerivAt x L.hasFDerivAt
  have hn := hi.smul (hasFDerivAt_id x)
  exact hn

lemma zderiv_apply (L : E→L[ℝ] ℝ) (x : E) (h : L x≠0) (v : E) :
    zderiv L x v=(L x)⁻¹ • (v-L v • zmap L x) := by
  simp only [zderiv,zmap,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply,ContinuousLinearMap.smulRight_apply,smul_eq_mul,smul_sub,smul_smul]
  have he : -(L x ^ 2)⁻¹ * L v = -(L x)⁻¹*(L v*(L x)⁻¹) := by field_simp [h]
  rw [he,neg_mul,neg_smul]
  abel

lemma chart_hasDeriv (L : E→L[ℝ] ℝ) (u x : E) (h : L x≠0) :
    HasFDerivAt (chart L u) (zderiv L x) x := by
  change HasFDerivAt (fun y=>zmap L y-u) (zderiv L x) x
  exact (z_hasDeriv L x h).sub_const u

lemma raw_gradient {f : E→ℝ} (hf : ContDiff ℝ 2 f) (L : E→L[ℝ] ℝ) (u x : E) (h : L x≠0) (v : E) :
    fderiv ℝ (rawLift L u f) x v =
      L v*f (chart L u x) + fderiv ℝ f (chart L u x) (v-L v • zmap L x) := by
  have h1 := (hf.differentiable (by norm_num) (chart L u x)).hasFDerivAt.comp x (chart_hasDeriv L u x h)
  have he := L.hasFDerivAt.mul h1
  change HasFDerivAt (rawLift L u f) _ x at he
  rw [he.fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,smul_eq_mul,zderiv_apply L x h,map_smul]
  field_simp [h]
  simp only [Function.comp_apply]
  ring

lemma raw_smooth {f : E→ℝ} (hf : ContDiff ℝ 2 f) (L : E→L[ℝ] ℝ) (u x : E) (h : L x≠0) :
    ContDiffAt ℝ 2 (rawLift L u f) x := by
  have hL : ContDiffAt ℝ 2 L x := L.contDiff.contDiffAt
  have hct : ContDiffAt ℝ 2 (chart L u) x := by
    unfold chart
    exact ((hL.inv h).smul contDiffAt_id).sub contDiffAt_const
  exact hL.mul (hf.contDiffAt.comp x hct)

lemma raw_hessian {f : E→ℝ} (hf : ContDiff ℝ 2 f) (L : E→L[ℝ] ℝ) (u x : E) (h : L x≠0) (v w : E) :
    D2 (rawLift L u f) x v w =
      D2 f (chart L u x) (v-L v • zmap L x) (w-L w • zmap L x) / L x := by
  let G := rawLift L u f
  let K := chart L u
  let S := zmap L
  let J := zderiv L x
  let U := fun y : E => w-L w • S y
  have hG := (raw_smooth hf L u x h).fderiv_right (m:=1) (by norm_num)
  have hG' := (hG.differentiableAt (by norm_num)).hasFDerivAt
  have hleft := (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp x hG'
  change HasFDerivAt (fun y=>fderiv ℝ G y w)
    ((ContinuousLinearMap.apply ℝ ℝ w).comp (D2 G x)) x at hleft
  have hgrad : (fun y=>fderiv ℝ G y w) =ᶠ[𝓝 x]
      (fun y=>L w*f (K y)+fderiv ℝ f (K y) (U y)) := by
    filter_upwards [L.continuous.continuousAt.eventually_ne h] with y hy
    exact raw_gradient hf L u y hy w
  have hleft' := hleft.congr_of_eventuallyEq hgrad.symm
  have hK : HasFDerivAt K J x := chart_hasDeriv L u x h
  have hS : HasFDerivAt S J x := z_hasDeriv L x h
  have hU : HasFDerivAt U (-(L w • J)) x := by
    have hh := (hasFDerivAt_const w x).sub (hS.const_smul (L w))
    rw [zero_sub] at hh
    exact hh
  have hf1 := (hf.differentiable (by norm_num) (K x)).hasFDerivAt.comp x hK
  have hf2 := ((hf.contDiffAt (x:=K x)).fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have hA := hf2.hasFDerivAt.comp x hK
  have hright := (hf1.const_smul (L w)).add (hA.clm_apply hU)
  have he := congrArg (fun T : E→L[ℝ] ℝ => T v) (hleft'.unique hright)
  change D2 G x v w=_ at he
  rw [he]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.neg_apply,ContinuousLinearMap.flip_apply,smul_eq_mul,map_neg,map_smul]
  change L w*fderiv ℝ f (K x) (J v) +
    (-(L w*fderiv ℝ f (K x) (J v)) + D2 f (K x) (J v) (U x)) = _
  rw [show J v=(L x)⁻¹ • (v-L v • S x) by exact zderiv_apply L x h v]
  simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,U,K,S]
  ring

end Baz
