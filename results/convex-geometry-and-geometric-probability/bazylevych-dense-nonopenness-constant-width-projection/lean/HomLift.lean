import Patch
import ChartBound
namespace Baz
open Set Filter Metric
open scoped Topology InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def chart (L : E→L[ℝ] ℝ) (u x : E) : E := (L x)⁻¹ • x-u
noncomputable def rawLift (L : E→L[ℝ] ℝ) (u : E) (f : E→ℝ) (x : E) : ℝ :=
  L x*f (chart L u x)
noncomputable def homLift (L : E→L[ℝ] ℝ) (u : E) (f : E→ℝ) (x : E) : ℝ :=
  if L x=0 then 0 else rawLift L u f x

lemma homLift_odd (L : E→L[ℝ] ℝ) (u : E) (f : E→ℝ) (x : E) :
    homLift L u f (-x) = -homLift L u f x := by
  unfold homLift rawLift chart
  rw [map_neg,inv_neg,neg_smul_neg]
  by_cases hx : L x=0 <;> simp [hx]

lemma homLift_hom (L : E→L[ℝ] ℝ) (u : E) (f : E→ℝ) : PosHom (homLift L u f) := by
  intro r hr x
  rcases eq_or_lt_of_le hr with rfl|hr
  · simp [homLift]
  have hc : chart L u (r • x)=chart L u x := by
    unfold chart
    rw [map_smul,smul_eq_mul,mul_inv_rev,smul_smul,mul_assoc,inv_mul_cancel₀ hr.ne',mul_one]
  unfold homLift rawLift
  rw [map_smul,smul_eq_mul,hc]
  by_cases hx : L x=0
  · simp [hx]
  · simp [mul_ne_zero hr.ne' hx,hx,mul_assoc]

lemma homLift_chart {u : E} (hu : ‖u‖=1) (f : E→ℝ) (w : E) (hw : ⟪u,w⟫_ℝ=0) :
    homLift (innerSL ℝ u) u f (u+w)=f w := by
  have he : (innerSL ℝ u) (u+w)=1 := by
    rw [innerSL_apply_apply,inner_add_right,real_inner_self_eq_norm_sq,hu,hw]
    norm_num
  simp [homLift,rawLift,chart,he]

lemma chart_cont (L : E→L[ℝ] ℝ) (u x : E) (hx : L x≠0) :
    ContinuousAt (chart L u) x := by
  unfold chart
  exact ((L.continuous.continuousAt.inv₀ hx).smul continuousAt_id).sub continuousAt_const

lemma chart_eq (L : E→L[ℝ] ℝ) (u x : E) (hx : L x≠0) :
    x=L x • (chart L u x+u) := by
  rw [chart,sub_add_cancel,smul_smul,mul_inv_cancel₀ hx,one_smul]

lemma homLift_eq_eventual (L : E→L[ℝ] ℝ) (u : E) (f : E→ℝ) (x : E) (hx : L x≠0) :
    homLift L u f =ᶠ[𝓝 x] rawLift L u f := by
  filter_upwards [L.continuous.continuousAt.eventually_ne hx] with y hy
  simp [homLift,hy]

lemma homLift_zero_eventual (L : E→L[ℝ] ℝ) {u : E} (hu : ‖u‖=1)
    {f : E→ℝ} (hf : ∀ w, 1≤‖w‖ → f w=0)
    {x : E} (hx : x≠0) (hL : L x=0) : homLift L u f =ᶠ[𝓝 x] (fun _=>0) := by
  have hn := norm_pos_iff.mpr hx
  have h1 : ∀ᶠ y : E in 𝓝 x, ‖x‖/2<‖y‖ :=
    continuousAt_const.eventually_lt continuous_norm.continuousAt (by linarith)
  have h2 : ∀ᶠ y : E in 𝓝 x, |L y|<‖x‖/4 :=
    ((continuous_abs.comp L.continuous).continuousAt).eventually_lt continuousAt_const (by change |L x|<‖x‖/4; rw [hL,abs_zero]; positivity)
  filter_upwards [h1,h2] with y hy hy'
  by_cases hLy : L y=0
  · simp [homLift,hLy]
  have hh : 1≤‖chart L u y‖ := by
    by_contra! h
    have hh := norm_add_le (chart L u y) u
    rw [hu] at hh
    have he := congrArg norm (chart_eq L u y hLy)
    rw [norm_smul,Real.norm_eq_abs] at he
    have ht := mul_le_mul_of_nonneg_left hh (abs_nonneg (L y))
    have ht' := mul_le_mul_of_nonneg_left h.le (abs_nonneg (L y))
    nlinarith
  simp [homLift,hLy,rawLift,hf _ hh]

lemma homLift_smooth {u : E} (hu : ‖u‖=1) {f : E→ℝ}
    (hf : ContDiff ℝ 2 f) (hzero : ∀ w, 1≤‖w‖ → f w=0) {x : E} (hx : x≠0) :
    ContDiffAt ℝ 2 (homLift (innerSL ℝ u) u f) x := by
  let L := innerSL ℝ u
  by_cases h : L x=0
  · exact (zero_jet_of_eventual (homLift_zero_eventual L hu hzero hx h)).1
  have hL : ContDiffAt ℝ 2 L x := L.contDiff.contDiffAt
  have hct : ContDiffAt ℝ 2 (chart L u) x := by
    unfold chart
    exact ((hL.inv h).smul contDiffAt_id).sub contDiffAt_const
  have hraw : ContDiffAt ℝ 2 (rawLift L u f) x := hL.mul (hf.contDiffAt.comp x hct)
  exact hraw.congr_of_eventuallyEq (homLift_eq_eventual L u f x h)

end Baz
