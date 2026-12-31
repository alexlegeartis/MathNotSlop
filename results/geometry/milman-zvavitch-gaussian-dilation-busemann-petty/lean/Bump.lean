import Cylinder
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace MZ
open Real MeasureTheory Set Filter Function Metric
open scoped ContDiff Topology
noncomputable section

/-- Smooth unit mass for Lebesgue dz, not mass for spherical coordinate
density; the latter is inserted separately in the Funk and volume
integrals. -/
structure Bump (a b:ℝ) where
  f : ℝ→ℝ
  nonneg : ∀ z,0≤f z
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f
  mass : (∫ z, f z)=1
  support : ∀ z, f z≠0 → a<z ∧ z<b

theorem bump_exists {a b:ℝ} (hab:a<b) : Nonempty (Bump a b) := by
  let c:ℝ:=(a+b)/2
  let β:ContDiffBump c:=⟨(b-a)/4,(b-a)/2,by linarith,by linarith⟩
  let d:ℝ:=∫ z, β z
  have hi:Integrable (fun z=>β z):=β.continuous.integrable_of_hasCompactSupport β.hasCompactSupport
  have hd:0<d:=by
    change 0<∫ z,β z
    apply (integral_pos_iff_support_of_nonneg (fun z=>β.nonneg' z) hi).2
    rw [β.support_eq]
    exact measure_ball_pos volume c β.rOut_pos
  refine ⟨⟨fun z=>β z/d,fun z=>div_nonneg β.nonneg hd.le,β.contDiff.div_const _,?_,?_,?_⟩⟩
  · have hh:=β.hasCompactSupport
    rw [hasCompactSupport_iff_eventuallyEq] at hh ⊢
    filter_upwards [hh] with z hz
    change β z=0 at hz
    simp [hz]
  · simp_rw [div_eq_mul_inv]
    rw [integral_mul_const]
    change d*d⁻¹=1
    exact mul_inv_cancel₀ hd.ne'
  · intro z hz
    by_contra hn
    have hh: β.rOut≤dist z c:=by
      rw [Real.dist_eq]
      dsimp [c,β]
      by_cases h:a<z
      · have hb:b≤z:=le_of_not_gt (fun ht=>hn ⟨h,ht⟩)
        rw [abs_of_nonneg (by linarith)]; linarith
      · have ha:z≤a:=le_of_not_gt h
        rw [abs_of_nonpos (by linarith)]; linarith
    have he:=β.zero_of_le_dist hh
    exact hz (by rw [he,zero_div])

def Bump.avg {a b:ℝ} (β:Bump a b) (g:ℝ→ℝ) : ℝ := ∫ z,β.f z*g z

theorem Bump.integ {a b:ℝ} (β:Bump a b) {g:ℝ→ℝ} (hg:Continuous g) :
    Integrable (fun z=>β.f z*g z) := by
  exact (β.smooth.continuous.mul hg).integrable_of_hasCompactSupport β.compact.mul_right

theorem Bump.avg_const {a b:ℝ} (β:Bump a b) (x:ℝ) :
    β.avg (fun _=>x)=x := by
  unfold Bump.avg
  rw [integral_mul_const,β.mass,one_mul]

theorem Bump.avg_le {a b:ℝ} (β:Bump a b) {g:ℝ→ℝ} (hg:Continuous g) {x:ℝ}
    (h:∀ z,β.f z≠0→g z≤x) : β.avg g≤x := by
  rw [←β.avg_const x]
  apply integral_mono (β.integ hg) (β.integ continuous_const)
  intro z
  by_cases hz:β.f z=0
  · simp [hz]
  · exact mul_le_mul_of_nonneg_left (h z hz) (β.nonneg z)

theorem Bump.le_avg {a b:ℝ} (β:Bump a b) {g:ℝ→ℝ} (hg:Continuous g) {x:ℝ}
    (h:∀ z,β.f z≠0→x≤g z) : x≤β.avg g := by
  rw [←β.avg_const x]
  apply integral_mono (β.integ continuous_const) (β.integ hg)
  intro z
  by_cases hz:β.f z=0
  · simp [hz]
  · exact mul_le_mul_of_nonneg_left (h z hz) (β.nonneg z)

/-- Witness any continuous constraints strictly satisfied at z0 by a
unit-mass smooth bump lying wholly on one prescribed side of z0. -/
theorem left_bump {lo z0:ℝ} (h:lo<z0) {U:Set ℝ} (hU:IsOpen U) (hz:z0∈U) :
    ∃ a,lo<a ∧ a<z0 ∧ ∃ β:Bump a z0,∀ z,β.f z≠0→z∈U := by
  obtain ⟨δ,hδ,hsub⟩:=Metric.isOpen_iff.mp hU z0 hz
  let e:=min (δ/2) ((z0-lo)/2)
  have he:0<e:=lt_min (by positivity) (by linarith)
  have le1:e≤δ/2:=min_le_left ..
  have le2:e≤(z0-lo)/2:=min_le_right ..
  obtain ⟨β⟩:=bump_exists (show z0-e<z0 by linarith)
  refine ⟨z0-e,by linarith,by linarith,β,?_⟩
  intro z hn
  have hh:=β.support z hn
  apply hsub
  rw [Metric.mem_ball,Real.dist_eq,abs_of_neg (by linarith [hh.2])]
  linarith [hh.1]

theorem right_bump {z0 hi:ℝ} (h:z0<hi) {U:Set ℝ} (hU:IsOpen U) (hz:z0∈U) :
    ∃ b,z0<b ∧ b<hi ∧ ∃ β:Bump z0 b,∀ z,β.f z≠0→z∈U := by
  obtain ⟨δ,hδ,hsub⟩:=Metric.isOpen_iff.mp hU z0 hz
  let e:=min (δ/2) ((hi-z0)/2)
  have he:0<e:=lt_min (by positivity) (by linarith)
  have le1:e≤δ/2:=min_le_left ..
  have le2:e≤(hi-z0)/2:=min_le_right ..
  obtain ⟨β⟩:=bump_exists (show z0<z0+e by linarith)
  refine ⟨z0+e,by linarith,by linarith,β,?_⟩
  intro z hn
  have hh:=β.support z hn
  apply hsub
  rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (by linarith [hh.1])]
  linarith [hh.2]

end
end MZ
