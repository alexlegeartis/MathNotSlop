import Original
import Mathlib.Analysis.Convex.Deriv
namespace Baz
open Set Filter Metric
open scoped Topology InnerProductSpace
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

lemma hom_zero {H : F→ℝ} (h : PosHom H) : H 0=0 := by
  simpa using h 0 le_rfl (0:F)

lemma hom_gradient_scale {H : F→ℝ} (h : PosHom H)
    (hs : ∀ x≠0, ContDiffAt ℝ 2 H x) {x : F} (hx : x≠0)
    {r : ℝ} (hr : 0<r) :
    fderiv ℝ H (r • x)=fderiv ℝ H x := by
  have hA := (hs (r • x) (smul_ne_zero hr.ne' hx)).differentiableAt (by norm_num)
  have hB := (hs x hx).differentiableAt (by norm_num)
  have h1 := hA.hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul r)
  have h2 := hB.hasFDerivAt.const_smul r
  have he : (H ∘ (fun y : F=>r • y))=(r • H) := by
    funext y
    exact h r hr.le y
  rw [he] at h1
  have hh := h1.unique h2
  ext y
  have hh' := congrArg (fun L : F→L[ℝ] ℝ => L y) hh
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,map_smul,smul_eq_mul] at hh'
  exact mul_left_cancel₀ hr.ne' hh'

lemma hom_euler {H : F→ℝ} (h : PosHom H)
    (hs : ∀ x≠0, ContDiffAt ℝ 2 H x) {x : F} (hx : x≠0) :
    fderiv ℝ H x x=H x := by
  have hA := (hs x hx).differentiableAt (by norm_num)
  have hlin := (hasDerivAt_id' (1:ℝ)).smul_const x
  have h1 := hA.hasFDerivAt.comp_hasDerivAt_of_eq 1 hlin (by simp)
  have h2 := (hasDerivAt_id' (1:ℝ)).mul_const (H x)
  have he : (fun r : ℝ=>H (r • x)) =ᶠ[𝓝 1] (fun r=>r*H x) := by
    filter_upwards [Ioi_mem_nhds (show (0:ℝ)<1 by norm_num)] with r hr
    exact h r hr.le x
  simpa only [one_smul] using (h1.congr_of_eventuallyEq he.symm).unique (by simpa using h2)

lemma hom_radial_zero {H : F→ℝ} (h : PosHom H)
    (hs : ∀ x≠0, ContDiffAt ℝ 2 H x) {x : F} (hx : x≠0) :
    D2 H x x=0 := by
  have hA := ((hs x hx).fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have hlin := (hasDerivAt_id' (1:ℝ)).smul_const x
  have h1 := hA.hasFDerivAt.comp_hasDerivAt_of_eq 1 hlin (by simp)
  have h2 := hasDerivAt_const (1:ℝ) (fderiv ℝ H x)
  have he : (fun r : ℝ=>fderiv ℝ H (r • x)) =ᶠ[𝓝 1] (fun _=>fderiv ℝ H x) := by
    filter_upwards [Ioi_mem_nhds (show (0:ℝ)<1 by norm_num)] with r hr
    exact hom_gradient_scale h hs hx hr
  have hh := (h1.congr_of_eventuallyEq he.symm).unique h2
  simpa [D2] using hh

lemma hom_hessian_scale {H : F→ℝ} (h : PosHom H)
    (hs : ∀ x≠0, ContDiffAt ℝ 2 H x) {x : F} (hx : x≠0)
    {r : ℝ} (hr : 0<r) (y : F) :
    D2 H (r • x) y=(r⁻¹) • D2 H x y := by
  have hA := ((hs (r • x) (smul_ne_zero hr.ne' hx)).fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have hB := ((hs x hx).fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have h1 := hA.hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul r)
  have he : ((fderiv ℝ H) ∘ (r • id)) =ᶠ[𝓝 x] fderiv ℝ H := by
    filter_upwards [continuous_id.continuousAt.eventually_ne hx] with z hz
    exact hom_gradient_scale h hs hz hr
  have hh := (h1.congr_of_eventuallyEq he.symm).unique hB.hasFDerivAt
  have hh' := congrArg (fun L : F→L[ℝ] F→L[ℝ] ℝ => L y) hh
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,map_smul] at hh'
  change r • D2 H (r • x) y=D2 H x y at hh'
  rw [←hh',smul_smul,inv_mul_cancel₀ hr.ne',one_smul]

/-- A positive semidefinite tangent Hessian suffices for all ambient directions
of the homogeneous function away from zero. -/
theorem hom_hessian_nonneg {H : F→ℝ} (h : PosHom H)
    (hs : ∀ x≠0, ContDiffAt ℝ 2 H x)
    (hc : ∀ x : F, ‖x‖=1 → ∀ y : F, ⟪x,y⟫_ℝ=0 → 0≤D2 H x y y)
    {x : F} (hx : x≠0) (y : F) : 0≤D2 H x y y := by
  have hn := norm_pos_iff.mpr hx
  let u := ‖x‖⁻¹ • x
  have hu : ‖u‖=1 := by simp [u,norm_smul,hn.ne']
  have hun : u≠0 := by intro h; rw [h,norm_zero] at hu; norm_num at hu
  have he : x=‖x‖ • u := by dsimp [u]; rw [smul_smul,mul_inv_cancel₀ hn.ne',one_smul]
  let w := y-⟪u,y⟫_ℝ • u
  have huw : ⟪u,w⟫_ℝ=0 := by
    change ⟪u,y-⟪u,y⟫_ℝ • u⟫_ℝ=0
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hu]
    ring
  have hsym : ∀ v w, D2 H u v w=D2 H u w v := (hs u hun).isSymmSndFDerivAt (by norm_num [minSmoothness])
  have hr := hom_radial_zero h hs hun
  have hew : y=w+⟪u,y⟫_ℝ • u := by dsimp [w]; abel
  have hyy : D2 H u y y=D2 H u w w := by
    have hu0 (v : F) : D2 H u u v=0 := by rw [hr]; rfl
    have hu0' (v : F) : D2 H u v u=0 := by rw [hsym,hu0]
    conv_lhs => rw [hew]
    simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,hu0,hu0',mul_zero,add_zero,zero_add]
  have hscale := hom_hessian_scale h hs hun hn y
  rw [←he] at hscale
  rw [hscale,ContinuousLinearMap.smul_apply,smul_eq_mul,hyy]
  exact mul_nonneg (inv_nonneg.mpr hn.le) (hc u hu w huw)

end Baz
