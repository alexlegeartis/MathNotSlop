import BarrierGridLimits
import BarrierWindowMass
open Filter Topology MeasureTheory intervalIntegral
open scoped BigOperators
namespace OSP.Erdos413

noncomputable def laplaceSum (ε L : ℝ) :=
  ∑ i ∈ Finset.range (numberLabels ε L), (1-((i+1:ℕ):ℝ)/(ε*L))

theorem laplace_sum_rate {ε : ℝ} (hε : 0<ε) :
    Tendsto (fun L => laplaceSum ε L / L) atTop (𝓝 (ε/2)) := by
  have H := unrounded_count_grid hε (fun x => 1-x) (continuous_const.sub continuous_id)
  have he : (∫ x in (0:ℝ)..1, (1-x)) = 1/2 := by
    rw [intervalIntegral.integral_sub]
    · norm_num
    · exact continuous_const.intervalIntegrable _ _
    · exact continuous_id.intervalIntegrable _ _
  rw [he,mul_one_div] at H
  exact H

theorem upper_laplace_rate {ε C : ℝ} (hε : 0<ε) (hC : 0<C) (hm : PrimeHarmonicMertens) :
    Tendsto (fun x : ℕ => (laplaceSum ε (scaleL x) *
      (∑ p ∈ primeWindow ε C x, (1:ℝ)/p))/(scaleL x)^2) atTop (𝓝 (ε/2)) := by
  have H := ((laplace_sum_rate hε).comp scaleL_atTop).mul (window_harmonic_rate hε hC hm)
  rw [mul_one] at H
  refine H.congr ?_
  intro x
  change (laplaceSum ε (scaleL x)/scaleL x) * ((∑ p ∈ primeWindow ε C x, (1:ℝ)/p)/scaleL x) = _
  rw [div_mul_div_comm,pow_two]

noncomputable def upperLaplaceWeight (ε : ℝ) (x : ℕ) :=
  ∏ i ∈ Finset.range (numberLabels ε (scaleL x)),
    (((i+1:ℕ):ℝ)/(ε*scaleL x)) ^ (((i+1:ℕ):ℝ)/ε)

theorem upper_laplace_weight_rate {ε : ℝ} (hε : 0<ε) :
    Tendsto (fun x : ℕ => Real.log (upperLaplaceWeight ε x)/(scaleL x)^2)
      atTop (𝓝 (-(ε/4))) := by
  have H := ((unrounded_barrier_entropy hε).comp scaleL_atTop).neg
  refine H.congr' ?_
  filter_upwards [scaleL_atTop.eventually_gt_atTop 0] with x hL
  let P := Finset.range (numberLabels ε (scaleL x))
  let z (i : ℕ) := ((i+1:ℕ):ℝ)/(ε*scaleL x)
  have hp (i : ℕ) : 0<z i := by
    dsimp [z]
    positivity
  change -((∑ i ∈ P, -(z i*Real.log (z i)))/scaleL x) =
    Real.log (∏ i ∈ P, z i ^ (((i+1:ℕ):ℝ)/ε))/(scaleL x)^2
  rw [Finset.sum_neg_distrib,neg_div,neg_neg,Real.log_prod (fun i _ =>
    (Real.rpow_pos_of_pos (hp i) _).ne')]
  simp_rw [Real.log_rpow (hp _)]
  rw [div_eq_mul_inv,Finset.sum_mul,div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  unfold z
  field_simp [hε.ne',hL.ne']
  <;> ring

#print axioms upper_laplace_rate
#print axioms upper_laplace_weight_rate
end OSP.Erdos413
