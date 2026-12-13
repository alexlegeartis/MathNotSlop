import BarrierAsymptotic
import BarrierVacancyRate
import BarrierStirlingRate
import BarrierCollisionRate
open Filter Topology
open scoped BigOperators
namespace OSP.Erdos413

theorem independent_lower_weight_rate {α : Type*} {l : Filter α}
    (L D B E : α → ℝ) (ε : ℝ)
    (hL : Tendsto L l atTop)
    (hD : Tendsto (fun x => Real.log (D x)/(L x)^2) l (𝓝 (-ε)))
    (hB : Tendsto (fun x => Real.log (B x)/(L x)^2) l (𝓝 (ε*3/4)))
    (hE : Tendsto E l (𝓝 0))
    (hpos : ∀ᶠ x in l, 0<D x ∧ 0<B x) :
    Tendsto (fun x => Real.log (D x*B x*(1-E x))/(L x)^2) l (𝓝 (-ε/4)) := by
  have H1 := (tendsto_const_nhds (x:=(1:ℝ))).sub hE
  rw [sub_zero] at H1
  have H2 := (Real.continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.comp H1
  rw [Real.log_one] at H2
  have H3 := H2.mul (hL.inv_tendsto_atTop.pow 2)
  rw [zero_mul] at H3
  have h := (hD.add hB).add H3
  rw [add_zero,show -ε+ε*3/4 = -ε/4 by ring] at h
  refine h.congr' ?_
  filter_upwards [hpos,(tendsto_order.1 hE).2 1 (by norm_num)] with x hx h1
  have hT : 0<1-E x := sub_pos.mpr h1
  change Real.log (D x)/(L x)^2 + Real.log (B x)/(L x)^2 +
    Real.log (1-E x) * ((L x)⁻¹)^2 = _
  rw [Real.log_mul (mul_ne_zero hx.1.ne' hx.2.ne') hT.ne',
      Real.log_mul hx.1.ne' hx.2.ne']
  ring

theorem actual_factorial_model_rate {ε C : ℝ} (hε : 0<ε) (hC : 0<C) (hm : PrimeHarmonicMertens) :
    let Rp (x : ℕ) := ∑ p ∈ primeWindow ε C x, (1:ℝ)/((p:ℝ)-numberLabels ε (scaleL x))
    Tendsto (fun x : ℕ => Real.log
      (Rp x ^ totalLabels ε x / (∏ i ∈ Finset.range (numberLabels ε (scaleL x)),
          ((labelCount ε i).factorial : ℝ)))/(scaleL x)^2)
      atTop (𝓝 (ε*3/4)) := by
  dsimp only
  let R (x : ℕ) := ∑ p ∈ primeWindow ε C x, (1:ℝ)/((p:ℝ)-numberLabels ε (scaleL x))
  have hr := window_shifted_rate hε hC hm
  have he := (factorial_error_rate ε hε).comp scaleL_atTop
  have H := (floor_grid_entropy hε).comp scaleL_atTop
  have hh := (Real.continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.comp hr
  rw [Real.log_one] at hh
  have J := (H.add ((label_total_rate ε hε).mul hh)).sub he
  rw [mul_zero,add_zero,sub_zero] at J
  refine J.congr' ?_
  filter_upwards [scaleL_atTop.eventually_gt_atTop 0,
    (tendsto_order.1 hr).1 (1/2) (by norm_num)] with x hL hx
  have hR : 0<R x := by
    have H' : (1:ℝ)/2<R x/scaleL x := hx
    have hh := (lt_div_iff₀ hL).mp H'
    exact (mul_pos (by norm_num : (0:ℝ)<1/2) hL).trans hh
  change (∑ i ∈ Finset.range (numberLabels ε (scaleL x)), lowerEntropy ((labelCount ε i:ℝ)/scaleL x))/scaleL x +
    ((totalLabels ε x:ℝ)/(scaleL x)^2)*Real.log (R x/scaleL x) -
    (∑ i ∈ Finset.range (numberLabels ε (scaleL x)),logFactorialError (labelCount ε i))/(scaleL x)^2 =
    Real.log (R x ^ totalLabels ε x /
     ∏ i ∈ Finset.range (numberLabels ε (scaleL x)), ((labelCount ε i).factorial:ℝ))/(scaleL x)^2
  rw [show totalLabels ε x=∑ i ∈ Finset.range (numberLabels ε (scaleL x)), labelCount ε i by rfl,
    log_rpower_factorial_entropy _ _ hR hL]
  push_cast
  field_simp [hL.ne']
  <;> ring

#print axioms independent_lower_weight_rate
#print axioms actual_factorial_model_rate
end OSP.Erdos413
