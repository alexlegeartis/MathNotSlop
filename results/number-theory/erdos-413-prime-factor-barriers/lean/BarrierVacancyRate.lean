import BarrierWindowMass
open Filter Topology
open scoped BigOperators
namespace OSP.Erdos413

noncomputable def windowVacancy (ε C : ℝ) (x : ℕ) :=
  ∏ p ∈ primeWindow ε C x, (1-(numberLabels ε (scaleL x):ℝ)/(p:ℝ))

theorem window_vacancy_defect (ε C : ℝ) (hε : 0<ε) :
    ∀ᶠ x : ℕ in atTop,
      let m := (numberLabels ε (scaleL x):ℝ)
      let H := ∑ p ∈ primeWindow ε C x, (1:ℝ)/p
      0 ≤ -Real.log (windowVacancy ε C x)-m*H ∧
      -Real.log (windowVacancy ε C x)-m*H ≤ 1 := by
  filter_upwards [window_numberLabels_eventually ε hε] with x hx
  dsimp only
  let m := numberLabels ε (scaleL x)
  let P := primeWindow ε C x
  have hm : 2≤m := hx
  have Hm : 2*m≤m^4 := by
    calc
      _ ≤ m*m := Nat.mul_le_mul_right m hm
      _ = m^2 := by ring
      _ ≤ m^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have Ha : 0<m^4 := by positivity
  have Hp (p:ℕ) (h:p∈P) : m^4<p := primeWindow_mem_lower h
  have Hp' p (hp:p∈P) : (m:ℝ)<(p:ℝ) := by
    exact_mod_cast (show m<p by have h:=Hp p hp;omega)
  have Hv p (hp:p∈P) : 0<1-(m:ℝ)/(p:ℝ) := by
    have hh := Hp' p hp
    have hpp := (Nat.cast_nonneg (α:=ℝ) m).trans_lt hh
    rw [sub_pos,div_lt_iff₀ hpp,one_mul]
    exact hh
  change 0 ≤ -Real.log (∏ p ∈ P, (1-(m:ℝ)/(p:ℝ))) - (m:ℝ)*(∑ p ∈ P, (1:ℝ)/p) ∧
      -Real.log (∏ p ∈ P, (1-(m:ℝ)/(p:ℝ))) - (m:ℝ)*(∑ p ∈ P, (1:ℝ)/p) ≤ 1
  rw [Real.log_prod (fun p hp => (Hv p hp).ne'),← Finset.sum_neg_distrib,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  simp only [mul_one_div]
  refine ⟨Finset.sum_nonneg (fun p hp => (scalar_log_vacancy p m (Nat.cast_nonneg _) (Hp' p hp)).1),
    (vacancy_log_defect P Ha Hm Hp).trans ?_⟩
  push_cast
  apply (div_le_iff₀ (by positivity : 0<(m:ℝ)^4)).mpr
  have ht : (2:ℝ)≤m := by exact_mod_cast hm
  have htt : (4:ℝ)≤(m:ℝ)^2 := by nlinarith
  nlinarith only [mul_nonneg (sub_nonneg.mpr htt) (sq_nonneg (m:ℝ))]

theorem window_vacancy_rate {ε C : ℝ} (hε : 0<ε) (hC : 0<C) (hm : PrimeHarmonicMertens) :
    Tendsto (fun x : ℕ => Real.log (windowVacancy ε C x)/(scaleL x)^2) atTop (𝓝 (-ε)) := by
  have H := (floor_linear_ratio hε).comp scaleL_atTop |>.mul (window_harmonic_rate hε hC hm)
  rw [mul_one] at H
  let e (x : ℕ) := -Real.log (windowVacancy ε C x)-
    (numberLabels ε (scaleL x):ℝ)*(∑ p ∈ primeWindow ε C x,(1:ℝ)/p)
  have he : Tendsto (fun x => e x/(scaleL x)^2) atTop (𝓝 0) := by
    have hI : Tendsto (fun x => (1:ℝ)/(scaleL x)^2) atTop (𝓝 0) := by
      have HD := (scaleL_atTop.inv_tendsto_atTop).pow 2
      rw [zero_pow (by decide : (2:ℕ)≠0)] at HD
      refine HD.congr ?_
      intro x
      change ((scaleL x)⁻¹)^2 = _
      rw [one_div, inv_pow]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hI ?_ ?_
    · filter_upwards [window_vacancy_defect ε C hε] with x hx
      exact div_nonneg hx.1 (sq_nonneg _)
    · filter_upwards [window_vacancy_defect ε C hε] with x hx
      exact div_le_div_of_nonneg_right hx.2 (sq_nonneg _)
  have J := (H.add he).neg
  rw [add_zero] at J
  exact J.congr (by intro x; simp only [Function.comp_def,numberLabels,e]; ring)

#print axioms window_vacancy_rate
end OSP.Erdos413
