import Tail
import Mathlib.Analysis.SpecialFunctions.Exp
open scoped BigOperators Topology
open Filter Set Function
namespace Kontorovich
noncomputable section

theorem scalar_atTop : Tendsto (fun m : ℕ=>(m:ℝ)/32) atTop atTop :=
  Tendsto.atTop_div_const (by norm_num) tendsto_natCast_atTop_atTop

theorem exp_tail_zero : Tendsto (fun m : ℕ=>Real.exp (-(m:ℝ)/32)) atTop (𝓝 0) := by
  have H := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp scalar_atTop
  simpa [Function.comp_def,neg_div] using H

theorem m_exp_tail_zero : Tendsto (fun m : ℕ=>(m:ℝ)*Real.exp (-(m:ℝ)/32)) atTop (𝓝 0) := by
  have H := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp scalar_atTop
  have K : Tendsto (fun m : ℕ=>(32:ℝ)*(((m:ℝ)/32)^1*Real.exp (-((m:ℝ)/32)))) atTop (𝓝 (32*0)) :=
    tendsto_const_nhds.mul H
  rw [mul_zero] at K
  refine K.congr ?_
  intro m
  rw [pow_one,neg_div]
  ring

theorem nu_phi_zero : Tendsto (fun m : ℕ=>expect (nu m) phi) atTop (𝓝 0) :=
  squeeze_zero (fun m=>expect_nonneg (nu_full m).1 phi phi_nonneg) nu_phi_upper m_exp_tail_zero

theorem nu_event_zero : Tendsto (fun m : ℕ=>mass (nu m) (event m)) atTop (𝓝 0) :=
  squeeze_zero (fun m=>mass_nonneg (nu_full m).1 _) nu_tail exp_tail_zero

theorem mu_event_one : Tendsto (fun m : ℕ=>mass (mu m) (event m)) atTop (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g:=fun m : ℕ=>1-Real.exp (-(m:ℝ)/32)) (h:=fun _=>1)
    (by simpa using tendsto_const_nhds.sub exp_tail_zero) tendsto_const_nhds
  · exact mu_event_lower
  · intro m
    exact mass_le_one (mu_full m).1 _

theorem mu_event_half : ∀ᶠ m : ℕ in atTop, (1:ℝ)/2 ≤ mass (mu m) (event m) := by
  have H := (tendsto_order.mp mu_event_one).1 (1/2) (by norm_num)
  exact H.mono fun _ h=>h.le

theorem ratio_zero : Tendsto (fun m : ℕ=>mass (nu m) (event m) / mass (mu m) (event m)) atTop (𝓝 0) := by
  have H := nu_event_zero.div mu_event_one (by norm_num : (1:ℝ)≠0)
  change Tendsto (fun m : ℕ=>mass (nu m) (event m) / mass (mu m) (event m)) atTop (𝓝 (0/1)) at H
  simpa using H

/-- In fact the lower-bounded dependent expectation exceeds any fixed finite
additive and multiplicative replacement (uniformly for sufficiently many blocks). -/
theorem arbitrary_constants_fail (a b : ℝ) :
    ∀ᶠ m : ℕ in atTop, 0<m ∧ a+b*expect (nu m) phi<expect (mu m) phi := by
  have H := (tendsto_order.mp nu_phi_zero).2 1 (by norm_num)
  obtain ⟨N,hN⟩:=exists_nat_gt (8*(|a| +|b| +1))
  have J : ∀ᶠ m : ℕ in atTop,N≤m := eventually_ge_atTop N
  filter_upwards [H,J,eventually_ge_atTop (1:ℕ)] with m h hm hpos
  refine ⟨by omega,?_⟩
  have hmR : (N:ℝ)≤m := by exact_mod_cast hm
  have e0 := expect_nonneg (nu_full m).1 phi phi_nonneg
  have hb : b*expect (nu m) phi≤|b| := by
    calc
      _ ≤ |b| *expect (nu m) phi := mul_le_mul_of_nonneg_right (le_abs_self b) e0
      _ ≤ |b| *1 := mul_le_mul_of_nonneg_left h.le (abs_nonneg b)
      _ = |b| := mul_one _
  linarith [le_abs_self a,mu_phi_lower m]

theorem conjecture_4_3_2_refuted :
    ∀ᶠ m : ℕ in atTop, 0<m ∧
      1+mixNorm (mu m)*expect (productMarginal (mu m)) phi<expect (mu m) phi := by
  filter_upwards [arbitrary_constants_fail 1 (3/2)] with m h
  obtain ⟨hm,h⟩:=h
  exact ⟨hm,by rw [mixing_norm m hm,nu_is_productMarginal]; exact h⟩

/-- The lower half of the proposed probability comparison fails for every
positive universal constant, with the original hypothesis μ(A)≥1/2. -/
theorem equation_6_1_refuted (c₀ : ℝ) (hc : 0<c₀) :
    ∀ᶠ m : ℕ in atTop, 0<m ∧ (1:ℝ)/2 ≤ mass (mu m) (event m) ∧
      mass (productMarginal (mu m)) (event m) / mass (mu m) (event m) <
        (c₀*mixNorm (mu m))⁻¹ := by
  have hp : 0<(c₀*(3/2:ℝ))⁻¹ := inv_pos.mpr (mul_pos hc (by norm_num))
  have H := (tendsto_order.mp ratio_zero).2 _ hp
  filter_upwards [H,mu_event_half,eventually_ge_atTop (1:ℕ)] with m h hμ hpos
  have hm : 0<m := by omega
  refine ⟨hm,hμ,?_⟩
  rw [mixing_norm m hm,nu_is_productMarginal]
  exact h

theorem ratio_upper_trivial {X : Type*} [Fintype X] {u v : Weight X} (hv : Valid v)
    (A : Set X) (hu : (1:ℝ)/2≤mass u A) {norm : ℝ} (hnorm : 1≤norm) :
    mass v A/mass u A≤2*norm := by
  have hp : 0<mass u A := by linarith
  apply (div_le_iff₀ hp).2
  calc
    _ ≤ 1 := mass_le_one hv A
    _ ≤ 2*mass u A := by linarith
    _ ≤ 2*norm*mass u A := mul_le_mul_of_nonneg_right (by linarith) hp.le

end
end Kontorovich
