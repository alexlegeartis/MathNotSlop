import Base
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecificLimits.Normed
open scoped ENNReal BigOperators
open Filter MeasureTheory Set Topology Finset
namespace KMW
noncomputable section

def c0Set : Set Seq := {x | Tendsto (fun n=>x n) atTop (𝓝 0)}
lemma c0_closed : IsClosed c0Set := by
  apply isClosed_of_closure_subset
  intro x hx
  show Tendsto (fun n=>x n) atTop (𝓝 0)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp hx (ε/2) (by linarith)
  have hy' := (Metric.tendsto_nhds.mp hy) (ε/2) (by linarith)
  filter_upwards [hy'] with n hn
  rw [dist_zero_right] at hn ⊢
  have H := seq_bound (x-y) n
  have he : ‖x n‖≤‖x n-y n‖+‖y n‖ := by simpa using norm_add_le (x n-y n) (y n)
  rw [dist_eq_norm] at hxy
  change ‖x n-y n‖≤‖x-y‖ at H
  linarith

lemma c0_convex : Convex ℝ c0Set := by
  intro x hx y hy a b ha hb hab
  show Tendsto (fun n=>(a•x+b•y) n) atTop (𝓝 0)
  have H := (hx.const_smul a).add (hy.const_smul b)
  simpa only [smul_zero,add_zero,lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,Pi.smul_apply] using H

lemma moment_c0 (z : ℂ) (hz : z∈odisk) : moment z (odisk_to_disk hz)∈c0Set := by
  change Tendsto (fun n=>z^(n+1)) atTop (𝓝 0)
  have H := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (show ‖z‖<1 from hz)
  simpa [pow_succ] using H.mul_const z
lemma body_c0 : body⊆c0Set := by
  apply closure_minimal _ c0_closed
  apply convexHull_min _ c0_convex
  rintro _ ⟨z,rfl⟩
  exact moment_c0 z.1 z.2

-- A uniform elementary power difference bound.
lemma pow_gap (z w : ℂ) {R : ℝ} (hR : 0≤R) (hz : ‖z‖≤R) (hw : ‖w‖≤R) (n : ℕ) :
    ‖z^(n+1)-w^(n+1)‖≤(n+1:ℝ)*R^n*‖z-w‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show z^(n+1+1)-w^(n+1+1)=z*(z^(n+1)-w^(n+1))+(z-w)*w^(n+1) by ring]
    calc
      _ ≤ ‖z*(z^(n+1)-w^(n+1))‖+‖(z-w)*w^(n+1)‖ := norm_add_le _ _
      _ ≤ R*((n+1:ℝ)*R^n*‖z-w‖)+‖z-w‖*R^(n+1) := by
        simp_rw [norm_mul,norm_pow]
        gcongr
      _ = _ := by push_cast; simp only [pow_succ]; ring

def radMom (R : ℝ) (hR : 0≤R) (hR1 : R<1) (u : Circ) : Seq :=
    moment ((R:ℂ)*(u:ℂ)) (odisk_to_disk (by change ‖(R:ℂ)*(u:ℂ)‖<1; rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hR,circ_norm,mul_one]; exact hR1))
@[simp] lemma radMom_coord (R : ℝ) (hR : 0≤R) (hR1 : R<1) (u : Circ) (n : ℕ) :
    radMom R hR hR1 u n = ((R:ℂ)*(u:ℂ))^(n+1) := rfl
lemma radMom_mem (R : ℝ) (hR : 0≤R) (hR1 : R<1) (u : Circ) : radMom R hR hR1 u∈body := by
  apply moment_mem
  change ‖(R:ℂ)*(u:ℂ)‖<1
  simpa [norm_mul,Complex.norm_real,Real.norm_of_nonneg hR,circ_norm] using hR1
lemma radMom_norm (R : ℝ) (hR : 0≤R) (hR1 : R<1) (u : Circ) : ‖radMom R hR hR1 u‖≤1 :=
  body_norm _ (radMom_mem R hR hR1 u)
lemma radMom_cont (R : ℝ) (hR : 0≤R) (hR1 : R<1) : Continuous (radMom R hR hR1) := by
  have hs : Summable (fun n : ℕ => (n+1:ℝ)*R^n) := by
    have H := summable_pow_mul_geometric_of_norm_lt_one (k:=1) (r:=R) (by rwa [Real.norm_of_nonneg hR])
    have G := summable_geometric_of_lt_one hR hR1
    simpa [add_mul] using H.add G
  let C := ∑' n : ℕ,(n+1:ℝ)*R^n
  have hC : 0≤C := tsum_nonneg fun n=>by positivity
  have HC (n : ℕ) : (n+1:ℝ)*R^n≤C := hs.le_tsum n (fun n _=>by positivity)
  have H : LipschitzWith (Real.toNNReal (C*R)) (radMom R hR hR1) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro u v
    rw [Real.coe_toNNReal _ (mul_nonneg hC hR),dist_eq_norm]
    apply lp.norm_le_of_forall_le (by positivity)
    intro n
    change ‖((R:ℂ)*(u:ℂ))^(n+1)-((R:ℂ)*(v:ℂ))^(n+1)‖≤_
    have h (u : Circ) : ‖(R:ℂ)*(u:ℂ)‖≤R := by simp [norm_mul,Complex.norm_real,Real.norm_of_nonneg hR,circ_norm]
    calc
      _ ≤ (n+1:ℝ)*R^n*‖(R:ℂ)*(u:ℂ)-(R:ℂ)*(v:ℂ)‖ := pow_gap _ _ hR (h u) (h v) n
      _ ≤ C*‖(R:ℂ)*(u:ℂ)-(R:ℂ)*(v:ℂ)‖ := mul_le_mul_of_nonneg_right (HC n) (norm_nonneg _)
      _ = _ := by rw [←mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg hR,←mul_assoc]; congr 1; exact (dist_eq_norm _ _).symm
  exact H.continuous

variable (μ : Measure Circ) [IsProbabilityMeasure μ]
def moments (n : ℕ) : ℂ := ∫ u : Circ,(u:ℂ)^(n+1) ∂μ
lemma moments_bound (n : ℕ) : ‖moments μ n‖≤1 := by
  apply (norm_integral_le_integral_norm _).trans
  simp [circ_norm,norm_pow]
def momSeq : Seq := boundedSeq (moments μ) 1 (moments_bound μ)
@[simp] lemma momSeq_coord (n : ℕ) : momSeq μ n=moments μ n := rfl
def Rajchman : Prop := Tendsto (moments μ) atTop (𝓝 0)

def yR (R : ℝ) (hR : 0≤R) (hR1 : R<1) : Seq := ∫ u,radMom R hR hR1 u ∂μ
lemma radMom_integrable (R : ℝ) (hR : 0≤R) (hR1 : R<1) : Integrable (radMom R hR hR1) μ :=
  Integrable.of_bound (radMom_cont R hR hR1).aestronglyMeasurable 1 (ae_of_all _ (radMom_norm R hR hR1))
lemma yR_mem (R : ℝ) (hR : 0≤R) (hR1 : R<1) : yR μ R hR hR1∈body :=
  body_convex.integral_mem body_closed (ae_of_all _ (radMom_mem R hR hR1)) (radMom_integrable μ R hR hR1)
lemma yR_coord (R : ℝ) (hR : 0≤R) (hR1 : R<1) (n : ℕ) :
    yR μ R hR hR1 n=(R:ℂ)^(n+1)*moments μ n := by
  let L : Seq→L[ℂ] ℂ := lp.evalCLM ℂ (fun _ : ℕ=>ℂ) ∞ n
  change L (∫ u,radMom R hR hR1 u ∂μ)=_
  rw [←L.integral_comp_comm (radMom_integrable μ R hR hR1)]
  change (∫ u,((R:ℂ)*(u:ℂ))^(n+1) ∂μ)=_
  simp only [mul_pow,integral_const_mul,moments]

lemma power_bound_near_one (R : ℝ) (hR : 0≤R) (hR1 : R≤1) (n : ℕ) :
    ‖(R:ℂ)^(n+1)-1‖≤(n+1:ℝ)*(1-R) := by
  have H := pow_gap (R:ℂ) 1 (R:=1) zero_le_one (by simpa [Complex.norm_real,Real.norm_of_nonneg hR]) (by simp) n
  rw [←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_of_nonpos (sub_nonpos.mpr hR1),neg_sub] at H
  simpa using H

def scale (k : ℕ) : ℝ := 1-1/(k+2:ℝ)
lemma scale_nonneg (k : ℕ) : 0≤scale k := by
  unfold scale
  apply sub_nonneg.mpr
  rw [div_le_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α:=ℝ) k]
lemma scale_lt (k : ℕ) : scale k<1 := by unfold scale; linarith [one_div_pos.mpr (by positivity : 0<(k+2:ℝ))]
theorem rajchman_mem (h : Rajchman μ) : momSeq μ∈body := by
  refine body_closed.mem_of_tendsto (b:=atTop) (f:=fun k : ℕ=>yR μ (scale k) (scale_nonneg k) (scale_lt k)) ?_ (Eventually.of_forall fun _=>yR_mem μ _ _ _)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp h) (ε/4) (by linarith))
  have hlim : Tendsto (fun k : ℕ=>(N+1:ℝ)*(1/(k+2:ℝ))) atTop (𝓝 0) := by
    have h₀ : Tendsto (fun k : ℕ=>1/(k+2:ℝ)) atTop (𝓝 0) :=
      by
        have HH : Tendsto (fun k : ℕ=>(k:ℝ)+2) atTop atTop := tendsto_atTop_mono (fun k=>by linarith) tendsto_natCast_atTop_atTop
        simpa [one_div,Function.comp_def] using (tendsto_inv_atTop_zero.comp HH)
    simpa using h₀.const_mul (N+1:ℝ)
  filter_upwards [(Metric.tendsto_nhds.mp hlim) (ε/2) (by linarith)] with k hk
  rw [dist_zero_right,Real.norm_of_nonneg (by positivity : 0≤(N+1:ℝ)*(1/(k+2:ℝ)))] at hk
  rw [dist_eq_norm]
  apply lt_of_le_of_lt (lp.norm_le_of_forall_le (C:=ε/2) (by positivity) ?_) (by linarith)
  intro n
  let R : ℝ := scale k
  have hR : 0≤R := scale_nonneg k
  have hR1 : R<1 := scale_lt k
  change ‖yR μ R hR hR1 n-moments μ n‖≤ε/2
  rw [yR_coord,←sub_one_mul,norm_mul]
  by_cases hn : N≤n
  · have hh := hN n hn
    rw [dist_zero_right] at hh
    have hpow : ‖(R:ℂ)^(n+1)-1‖≤2 := by
      exact (norm_sub_le _ _).trans (by rw [norm_pow,Complex.norm_real,Real.norm_of_nonneg hR,norm_one]; linarith [(show R^(n+1)≤1 from pow_le_one₀ hR hR1.le)])
    calc
      _ ≤ 2*‖moments μ n‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ ≤ _ := by linarith
  · have H := power_bound_near_one R hR hR1.le n
    calc
      _ ≤ ((n+1:ℝ)*(1-R))*1 := mul_le_mul H (moments_bound μ n) (norm_nonneg _) (by positivity)
      _ ≤ (N+1:ℝ)*(1/(k+2:ℝ)) := by
        rw [mul_one,show 1-R=1/(k+2:ℝ) by dsimp [R,scale]; ring]
        gcongr
        omega
      _ ≤ _ := hk.le

lemma pairing_moments (b : Coeff) : pairing b (momSeq μ)=∫ u : Circ,value b (u:ℂ) ∂μ := by
  let f (n : ℕ) (u : Circ) := b n*(u:ℂ)^(n+1)
  have hi (n : ℕ) : Integrable (f n) μ := by
    apply Integrable.of_bound (C:=‖b n‖)
    · exact (continuous_const.mul (continuous_subtype_val.pow _)).aestronglyMeasurable
    · exact ae_of_all _ (fun u=>by simp [f,norm_mul,norm_pow,circ_norm])
  have hs : Summable (fun n=>∫ u,‖f n u‖ ∂μ) := by
    simpa [f,norm_mul,norm_pow,circ_norm] using coeff_summable b
  change pairing b (momSeq μ)=(∫ u, ∑' n,f n u ∂μ)
  rw [←integral_tsum_of_summable_integral_norm hi hs]
  unfold pairing
  congr 1
  funext n
  change b n*moments μ n=(∫ u,b n*(u:ℂ)^(n+1) ∂μ)
  rw [integral_const_mul,moments]
end
end KMW
