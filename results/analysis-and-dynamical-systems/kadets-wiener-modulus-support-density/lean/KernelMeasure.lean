import KernelScalar
import Moment
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
open scoped ENNReal
open Filter MeasureTheory Set Topology
namespace KMW
noncomputable section

/-- Only lower growth is needed. The probability is Rajchman on the circle. -/
structure RegularMeasure (δ L : ℝ) where
  μ : Measure Circ
  prob : IsProbabilityMeasure μ
  E : Set ℂ
  compact : IsCompact E
  nonempty : E.Nonempty
  sphere : ∀ z∈E,‖z‖=1
  near : ∀ z∈E,‖z-1‖≤δ
  support : ∀ᵐ u : Circ ∂μ,(u:ℂ)∈E
  lower : ∀ z∈E, ∀ r : ℝ,0<r → r≤4*δ →
    L*(r/δ)^α≤μ.real {u : Circ|‖(u:ℂ)-z‖≤r}
  raj : Rajchman μ

/-- Classical small rational-ratio Cantor measures (lower cylinder mass and
    the Salem–Erdős Rajchman criterion), scaled to a small angular interval. -/
def CantorInput : Prop := ∃ L : ℝ,0<L ∧ ∀ δ : ℝ,0<δ → δ≤1/10 → Nonempty (RegularMeasure δ L)
def H (μ : Measure Circ) (z : ℂ) : ℂ := ∫ u,kernel z u ∂μ
/-- Analyticity of the fractional Cauchy transform of any finite circle measure,
    on the open unit disk. Hibschweiler–MacGregor, Fractional Cauchy Transforms,
    Ch. 1. No boundary or approximation assertions. -/
def CauchyAnalyticInput : Prop := ∀ μ : Measure Circ, ∀ [IsFiniteMeasure μ], DifferentiableOn ℂ (H μ) odisk

variable {δ L : ℝ} (D : RegularMeasure δ L)
def rad (z : ℂ) : ℝ := Metric.infDist z D.E
lemma rad_nonneg (z : ℂ) : 0≤rad D z := Metric.infDist_nonneg
lemma rad_eq_zero {z : ℂ} (hz : z∈D.E) : rad D z=0 := Metric.infDist_zero_of_mem hz
lemma rad_pos {z : ℂ} (hz : z∉D.E) : 0<rad D z := (D.compact.isClosed.notMem_iff_infDist_pos D.nonempty).mp hz
lemma rad_le {z u : ℂ} (hu : u∈D.E) : rad D z≤‖z-u‖ := by simpa [rad,dist_eq_norm] using Metric.infDist_le_dist_of_mem (x:=z) hu
lemma rad_add (z w : ℂ) : rad D w≤rad D z+‖z-w‖ := by
  simpa [rad,dist_eq_norm,norm_sub_rev] using Metric.infDist_le_infDist_add_dist (s:=D.E) (x:=w) (y:=z)
lemma rad_near {z : ℂ} (hz : ‖z-1‖≤3*δ) : rad D z≤4*δ := by
  obtain ⟨u,hu⟩ := D.nonempty
  exact (rad_le D hu).trans (by have h:=norm_sub_le (z-1) (u-1); rw [show z-1-(u-1)=z-u by ring] at h; linarith [D.near u hu])
lemma rad_far {z : ℂ} (hz : 2*δ≤‖z-1‖) : ‖z-1‖/2≤rad D z := by
  obtain ⟨u,hu,he⟩ := D.compact.exists_infDist_eq_dist D.nonempty z
  change rad D z=dist z u at he
  rw [he,dist_eq_norm]
  have h := norm_add_le (z-u) (u-1)
  rw [show z-u+(u-1)=z-1 by ring] at h
  linarith [D.near u hu]

lemma powker_measurable : Measurable powker := by
  classical
  have he : powker=({0}:Set ℂ).piecewise (fun _=>0) (fun w=>Complex.exp (Complex.log w*(-(a:ℂ)))) := by
    funext w
    by_cases hw : w=0
    · subst w; simp [powker,Complex.zero_cpow,show -(a:ℂ)≠0 by norm_num [a]]
    · simp [powker,hw,Complex.cpow_def_of_ne_zero hw]
  rw [he]
  exact Measurable.piecewise (measurableSet_singleton _) measurable_const
    (Complex.continuous_exp.measurable.comp (Complex.measurable_log.mul_const _))
lemma kernel_measurable (z : ℂ) : Measurable (kernel z) := by
  apply powker_measurable.comp
  unfold warg
  fun_prop

lemma kernel_integrable {z : ℂ} (hz : z∉D.E) : Integrable (kernel z) D.μ := by
  letI := D.prob
  apply Integrable.of_bound (C:=rad D z^(-a)) (kernel_measurable z).aestronglyMeasurable
  filter_upwards [D.support] with u hu
  have hzu : z≠(u:ℂ) := fun e=>hz (e.symm ▸ hu)
  rw [kernel_norm z u hzu]
  exact Real.rpow_le_rpow_of_nonpos (rad_pos D hz) (rad_le D hu) (by norm_num [a])
lemma H_upper {z : ℂ} (hz : z∉D.E) {r : ℝ} (hr : 0<r) (h : r≤rad D z) :
    ‖H D.μ z‖≤r^(-a) := by
  letI := D.prob
  apply (norm_integral_le_integral_norm _).trans
  have H := integral_mono_ae (kernel_integrable D hz).norm (integrable_const (r^(-a))) (show ∀ᵐ u ∂D.μ,‖kernel z u‖≤r^(-a) from by
    filter_upwards [D.support] with u hu
    rw [kernel_norm z u (fun e=>hz (e.symm ▸ hu))]
    exact Real.rpow_le_rpow_of_nonpos hr (h.trans (rad_le D hu)) (by norm_num [a]))
  simpa using H
lemma H_sector {z : ℂ} (hz : z∈disk) (hzE : z∉D.E) : κ*‖H D.μ z‖≤(H D.μ z).re := by
  letI := D.prob
  have hK := kernel_integrable D hzE
  calc
    _ ≤ κ*(∫ u,‖kernel z u‖ ∂D.μ) := mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) κpos.le
    _ = ∫ u,κ*‖kernel z u‖ ∂D.μ := (integral_const_mul _ _).symm
    _ ≤ ∫ u,(kernel z u).re ∂D.μ := integral_mono_ae (hK.norm.const_mul _) (Complex.reCLM.integrable_comp hK) (by
      filter_upwards [D.support] with u hu
      exact kernel_sector z hz u (fun e=>hzE (e.symm ▸ hu)))
    _ = _ := Complex.reCLM.integral_comp_comm hK

lemma H_gap {z w : ℂ} (hz : z∈disk) (hw : w∈disk) (hzE : z∉D.E) (hwE : w∉D.E)
    {r : ℝ} (hr : 0<r) (h : r≤rad D z) (hh : ‖z-w‖≤r/2) :
    ‖H D.μ z-H D.μ w‖≤4*‖z-w‖*r^(-a-1) := by
  letI := D.prob
  have hi := kernel_integrable D hzE
  have hj := kernel_integrable D hwE
  unfold H
  rw [←integral_sub hi hj]
  apply (norm_integral_le_integral_norm _).trans
  have H := integral_mono_ae (hi.sub hj).norm (integrable_const (4*‖z-w‖*r^(-a-1))) (show ∀ᵐ u ∂D.μ,‖kernel z u-kernel w u‖≤4*‖z-w‖*r^(-a-1) from by
    filter_upwards [D.support] with u hu
    exact kernel_gap z w hz hw u hr (h.trans (rad_le D hu)) hh)
  simpa using H

def lowerK (L : ℝ) := κ*(2:ℝ)^(-a)*L
lemma lowerK_pos (hL : 0<L) : 0<lowerK L := mul_pos (mul_pos κpos (Real.rpow_pos_of_pos (by norm_num) _)) hL
lemma H_lower (hδ : 0<δ) (hL : 0<L) {z : ℂ} (hz : z∈disk) (hzE : z∉D.E)
    (hr : rad D z≤4*δ) :
    lowerK L*δ^(-α)*(rad D z)^(-νexp)≤‖H D.μ z‖ := by
  letI := D.prob
  let r := rad D z
  have hpr : 0<r := rad_pos D hzE
  obtain ⟨v,hv,he⟩ := D.compact.exists_infDist_eq_dist D.nonempty z
  change r=dist z v at he
  let S : Set Circ := {u|‖(u:ℂ)-v‖≤r}
  have hS : MeasurableSet S := isClosed_le (continuous_subtype_val.sub continuous_const |>.norm) continuous_const |>.measurableSet
  have hmass := D.lower v hv r hpr hr
  have hK := kernel_integrable D hzE
  have Hmono : (∫ u,S.indicator (fun _=>(κ*(2*r)^(-a))) u ∂D.μ)≤(∫ u,(kernel z u).re ∂D.μ) := by
    apply integral_mono_ae ((integrable_const _).indicator hS) (Complex.reCLM.integrable_comp hK)
    filter_upwards [D.support] with u hu
    have hu' : z≠(u:ℂ) := fun e=>hzE (e.symm ▸ hu)
    have hsec := kernel_sector z hz u hu'
    have hnon := mul_nonneg κpos.le (norm_nonneg (kernel z u))
    by_cases huS : u∈S
    · rw [indicator_of_mem huS]
      have hzu : ‖z-(u:ℂ)‖≤2*r := calc
        _ ≤ ‖z-v‖+‖v-(u:ℂ)‖ := by simpa using norm_add_le (z-v) (v-(u:ℂ))
        _ ≤ _ := by
          rw [dist_eq_norm] at he
          rw [←he,norm_sub_rev]
          have hh : ‖(u:ℂ)-v‖≤r := huS; linarith
      have hnorm := Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr (sub_ne_zero.mpr hu')) hzu (by norm_num [a] : -a≤0)
      rw [kernel_norm _ _ hu'] at hsec
      exact (mul_le_mul_of_nonneg_left hnorm κpos.le).trans hsec
    · rw [indicator_of_notMem huS]
      exact hnon.trans hsec
  rw [integral_indicator_const _ hS,smul_eq_mul] at Hmono
  change _≤∫ u,Complex.reCLM (kernel z u) ∂D.μ at Hmono
  rw [Complex.reCLM.integral_comp_comm hK] at Hmono
  change _≤(H D.μ z).re at Hmono
  have hb : L*(r/δ)^α*(κ*(2*r)^(-a))≤‖H D.μ z‖ :=
    (mul_le_mul_of_nonneg_right hmass (mul_nonneg κpos.le (Real.rpow_nonneg (by positivity) _))).trans (Hmono.trans (Complex.re_le_norm _))
  have heq : L*(r/δ)^α*(κ*(2*r)^(-a))=lowerK L*δ^(-α)*r^(-νexp) := by
    rw [Real.div_rpow hpr.le hδ.le,Real.mul_rpow (by norm_num : (0:ℝ)≤2) hpr.le,Real.rpow_neg hδ.le]
    rw [show -νexp=α+(-a) by norm_num [νexp,α,a],Real.rpow_add hpr]
    unfold lowerK
    rw [div_eq_mul_inv]
    ring
  rw [heq] at hb
  exact hb
end
end KMW
