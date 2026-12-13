import BarrierWindowMass
import BarrierGridLimits
open Filter Topology MeasureTheory intervalIntegral
open scoped BigOperators
namespace OSP.Erdos413

noncomputable def totalLabels (ε : ℝ) (x : ℕ) :=
  ∑ i ∈ Finset.range (numberLabels ε (scaleL x)), labelCount ε i

theorem label_total_rate (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun x : ℕ => (totalLabels ε x:ℝ)/(scaleL x)^2) atTop (𝓝 (ε/2)) := by
  have H := (floor_count_grid hε id continuous_id).comp scaleL_atTop
  have HH : (∫ x in (0:ℝ)..1, (id x : ℝ)) = 1/2 := by simp
  rw [HH,mul_one_div] at H
  refine H.congr ?_
  intro x
  simp only [Function.comp_def,id_eq,totalLabels,Nat.cast_sum,div_eq_mul_inv,← Finset.sum_mul]
  rw [pow_two, mul_inv, Finset.sum_mul]
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem collision_ratio_abstract {α : Type*} {l : Filter α} (K R m L : α → ℝ)
    {c ε : ℝ} (hε : 0<ε) (hL : Tendsto L l atTop)
    (hK : Tendsto (fun x => K x/(L x)^2) l (𝓝 c))
    (hR : Tendsto (fun x => R x/L x) l (𝓝 1))
    (hm : Tendsto (fun x => m x/L x) l (𝓝 ε)) :
    Tendsto (fun x => (K x)^2 * (4/((m x)^4 * (R x)^2))) l (𝓝 0) := by
  have Hm := (hm.pow 4).mul (hR.pow 2)
  rw [one_pow,mul_one] at Hm
  have hd := (hK.pow 2).div Hm (pow_ne_zero _ hε.ne')
  have hi := hL.inv_tendsto_atTop.pow 2
  rw [zero_pow (by decide : (2:ℕ)≠0)] at hi
  have J := (hd.mul hi).const_mul (4:ℝ)
  simp only [mul_zero] at J
  refine J.congr' ?_
  filter_upwards [hL.eventually_gt_atTop 0,
    (tendsto_order.1 hm).1 (ε/2) (half_lt_self hε),
    (tendsto_order.1 hR).1 (1/2) (by norm_num)] with x hl hh hr
  have hmp : (0:ℝ)<m x := by
     exact (mul_pos (half_pos hε) hl).trans ((lt_div_iff₀ hl).mp hh)
  have hRp : (0:ℝ)<R x := by
     exact (mul_pos (by norm_num : (0:ℝ)<1/2) hl).trans ((lt_div_iff₀ hl).mp hr)
  change 4 * (((K x/(L x)^2)^2 / ((m x/L x)^4 * (R x/L x)^2)) * ((L x)⁻¹)^2) = _
  field_simp [hl.ne',hmp.ne',hRp.ne']
  <;> ring

#print axioms label_total_rate
#print axioms collision_ratio_abstract
end OSP.Erdos413
