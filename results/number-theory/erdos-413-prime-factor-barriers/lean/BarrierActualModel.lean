import BarrierActualCollision
import BarrierIndependentLogRate
open Filter Topology
open scoped BigOperators
namespace OSP.Erdos413

noncomputable def lowerIndependentWeight (ε C : ℝ) (x : ℕ) :=
  windowVacancy ε C x *
  ((shiftedWindowMass ε C x)^(totalLabels ε x) /
   (∏ i ∈ Finset.range (numberLabels ε (scaleL x)), ((labelCount ε i).factorial:ℝ))) *
  (1-collisionDefect ε C x)

theorem lower_independent_weight_rate {ε C : ℝ} (hε : 0<ε) (hC : 0<C) (hm : PrimeHarmonicMertens) :
    Tendsto (fun x : ℕ => Real.log (lowerIndependentWeight ε C x)/(scaleL x)^2)
      atTop (𝓝 (-ε/4)) := by
  apply independent_lower_weight_rate scaleL (windowVacancy ε C)
    (fun x => (shiftedWindowMass ε C x)^(totalLabels ε x)/
      (∏ i ∈ Finset.range (numberLabels ε (scaleL x)), ((labelCount ε i).factorial:ℝ)))
    (collisionDefect ε C) ε scaleL_atTop (window_vacancy_rate hε hC hm)
    (actual_factorial_model_rate hε hC hm) (window_collision_rate hε hC hm)
  filter_upwards [window_numberLabels_eventually ε hε,scaleL_atTop.eventually_gt_atTop 0,
    (tendsto_order.1 (window_shifted_rate hε hC hm)).1 (1/2) (by norm_num)] with x hx hL hR
  let m := numberLabels ε (scaleL x)
  have Hm : 2*m≤m^4 := by
    calc
      _ ≤ m*m := Nat.mul_le_mul_right m hx
      _ = m^2 := by ring
      _ ≤ m^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have H : 0<shiftedWindowMass ε C x := by
    have hh : (1:ℝ)/2<shiftedWindowMass ε C x/scaleL x := hR
    exact (mul_pos (by norm_num : (0:ℝ)<1/2) hL).trans ((lt_div_iff₀ hL).mp hh)
  constructor
  · apply Finset.prod_pos
    intro p hp
    have H' : m^4<p := primeWindow_mem_lower hp
    have HH : (m:ℝ)<p := by exact_mod_cast (show m<p by omega)
    have hpp := (Nat.cast_nonneg (α:=ℝ) m).trans_lt HH
    change 0<1-(m:ℝ)/(p:ℝ)
    rw [sub_pos, div_lt_iff₀ hpp, one_mul]
    exact HH
  · apply div_pos (pow_pos H _)
    exact Finset.prod_pos (fun i hi => Nat.cast_pos.mpr (Nat.factorial_pos _))

#print axioms lower_independent_weight_rate
end OSP.Erdos413
