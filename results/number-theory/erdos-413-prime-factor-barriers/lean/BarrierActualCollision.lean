import BarrierCollisionRate
open Filter Topology
open scoped BigOperators
namespace OSP.Erdos413

noncomputable def shiftedWindowMass (ε C : ℝ) (x : ℕ) :=
  ∑ p ∈ primeWindow ε C x, (1:ℝ)/((p:ℝ)-numberLabels ε (scaleL x))

noncomputable def collisionDefect (ε C : ℝ) (x : ℕ) :=
  (totalLabels ε x:ℝ)^2 *
  ((∑ p ∈ primeWindow ε C x,
     (1:ℝ)/((p:ℝ)-numberLabels ε (scaleL x))^2)/(shiftedWindowMass ε C x)^2)

theorem window_collision_rate {ε C : ℝ} (hε : 0<ε) (hC : 0<C) (hm : PrimeHarmonicMertens) :
    Tendsto (collisionDefect ε C) atTop (𝓝 0) := by
  have H := collision_ratio_abstract (fun x => (totalLabels ε x:ℝ)) (shiftedWindowMass ε C)
    (fun x => (numberLabels ε (scaleL x):ℝ)) scaleL hε scaleL_atTop
    (label_total_rate ε hε) (window_shifted_rate hε hC hm) ((floor_linear_ratio hε).comp scaleL_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H ?_ ?_
  · exact Eventually.of_forall (fun x => by unfold collisionDefect; positivity)
  · filter_upwards [window_numberLabels_eventually ε hε] with x hx
    let m := numberLabels ε (scaleL x)
    change (totalLabels ε x:ℝ)^2 *
      ((∑ p ∈ primeWindow ε C x, (1:ℝ)/((p:ℝ)-m)^2)/(shiftedWindowMass ε C x)^2) ≤ _
    have Hm : 2*m≤m^4 := by
      calc
        _ ≤ m*m := Nat.mul_le_mul_right m hx
        _ = m^2 := by ring
        _ ≤ m^4 := Nat.pow_le_pow_right (by omega) (by decide)
    have hmp : 0<m := by omega
    have H' := shifted_prime_defect (primeWindow ε C x) (pow_pos hmp 4) Hm
      (fun p hp => primeWindow_mem_lower hp)
    apply (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right H' (sq_nonneg (shiftedWindowMass ε C x)))
      (sq_nonneg (totalLabels ε x:ℝ))).trans_eq
    push_cast
    rw [div_div]

#print axioms window_collision_rate
end OSP.Erdos413
