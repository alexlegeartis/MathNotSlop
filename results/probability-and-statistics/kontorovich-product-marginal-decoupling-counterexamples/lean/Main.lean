import Limits
import Consistency
open scoped BigOperators Topology
open Filter Set Function
namespace Kontorovich
noncomputable section

/-- All four quantitative inequalities for the exact Fin(2m)-word law.
The product law is not a freely chosen comparison: fin_nu_product
identifies it with the product of the dependent law's marginals. -/
theorem quantitative_fin (m : ℕ) :
    (m:ℝ)/8≤expect (finMu m) (finPhi (m:=m)) ∧
    expect (finProductMarginal (finMu m)) (finPhi (m:=m))≤
      (m:ℝ)*Real.exp (-(m:ℝ)/32) ∧
    mass (finProductMarginal (finMu m)) (finEvent m)≤Real.exp (-(m:ℝ)/32) ∧
    1-Real.exp (-(m:ℝ)/32)≤mass (finMu m) (finEvent m) := by
  rw [fin_nu_product,fin_mu_expect,fin_nu_expect,fin_mu_mass,fin_nu_mass]
  exact ⟨mu_phi_lower m,nu_phi_upper m,nu_tail m,mu_event_lower m⟩

theorem finite_ratio_explicit (m : ℕ) (hm : 0<m) :
    mass (finProductMarginal (finMu m)) (finEvent m)/mass (finMu m) (finEvent m) ≤
      Real.exp (-(m:ℝ)/32)/(1-Real.exp (-(m:ℝ)/32)) := by
  rw [fin_nu_product,fin_mu_mass,fin_nu_mass]
  have Hm : 0<(m:ℝ) := by exact_mod_cast hm
  have H : 0<1-Real.exp (-(m:ℝ)/32) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have J := mu_event_lower m
  have hpos := H.trans_le J
  calc
    _ ≤ Real.exp (-(m:ℝ)/32)/mass (mu m) (event m) :=
      div_le_div_of_nonneg_right (nu_tail m) hpos.le
    _ ≤ _ := div_le_div_of_nonneg_left (Real.exp_pos _).le H J

theorem fin_expect_zero :
    Tendsto (fun m : ℕ=>expect (finProductMarginal (finMu m)) (finPhi (m:=m))) atTop (𝓝 0) := by
  simp_rw [fin_nu_product,fin_nu_expect]
  exact nu_phi_zero

theorem fin_prod_event_zero :
    Tendsto (fun m : ℕ=>mass (finProductMarginal (finMu m)) (finEvent m)) atTop (𝓝 0) := by
  simp_rw [fin_nu_product,fin_nu_mass]
  exact nu_event_zero

theorem fin_dep_event_one :
    Tendsto (fun m : ℕ=>mass (finMu m) (finEvent m)) atTop (𝓝 1) := by
  simp_rw [fin_mu_mass]
  exact mu_event_one

theorem fin_ratio_zero :
    Tendsto (fun m : ℕ=>mass (finProductMarginal (finMu m)) (finEvent m) /
      mass (finMu m) (finEvent m)) atTop (𝓝 0) := by
  simp_rw [fin_nu_product,fin_nu_mass,fin_mu_mass]
  exact ratio_zero

theorem fin_additive_fail :
    ∀ᶠ m : ℕ in atTop, 0<m ∧
      1+finMixNorm (finMu m)*expect (finProductMarginal (finMu m)) (finPhi (m:=m)) <
        expect (finMu m) (finPhi (m:=m)) := by
  simp_rw [fin_norm_transport,fin_nu_product,fin_mu_expect,fin_nu_expect]
  simpa only [nu_is_productMarginal] using conjecture_4_3_2_refuted

theorem fin_ratio_fail (c₀ : ℝ) (hc : 0<c₀) :
    ∀ᶠ m : ℕ in atTop, 0<m ∧ (1:ℝ)/2≤mass (finMu m) (finEvent m) ∧
      mass (finProductMarginal (finMu m)) (finEvent m) / mass (finMu m) (finEvent m) <
        (c₀*finMixNorm (finMu m))⁻¹ := by
  simp_rw [fin_norm_transport,fin_nu_product,fin_mu_mass,fin_nu_mass]
  simpa only [nu_is_productMarginal] using equation_6_1_refuted c₀ hc

/-- Negative answer to thesis Conjecture 4.3.2 and its repetition in §6.2.
The universal statement fails already on the full-support binary subclass
of its domain, with the original unnormalized Hamming metric. -/
theorem no_additive_conjecture :
    ¬∀(n : ℕ),0<n→∀(w : Weight (FinWord n)),FullSupport w→
      ∀(f : FinWord n→ℝ),(∀x,0≤f x)→(∀x y,|f x-f y|≤finHamming x y)→
        expect w f≤1+finMixNorm w*expect (finProductMarginal w) f := by
  intro H
  obtain ⟨m,hm,h⟩ := fin_additive_fail.exists
  have J := H (2*m) (by omega) (finMu m) (fin_mu_full m) (finPhi (m:=m))
        fin_phi_nonneg fin_phi_lip
  exact not_lt_of_ge J h

/-- Stronger companion exactly as in the note: no finite functions of the
mixing norm alone can supply an additive term and a multiplier. -/
theorem no_dimension_free_functions (a b : ℝ→ℝ) :
    ∀ᶠ m : ℕ in atTop,0<m ∧
      a (finMixNorm (finMu m))+b (finMixNorm (finMu m))*
        expect (finProductMarginal (finMu m)) (finPhi (m:=m)) <
      expect (finMu m) (finPhi (m:=m)) := by
  filter_upwards [arbitrary_constants_fail (a (3/2)) (b (3/2))] with m h
  obtain ⟨hm,h⟩:=h
  exact ⟨hm,by rw [fin_norm m hm,fin_nu_product,fin_nu_expect,fin_mu_expect]; exact h⟩

/-- Negative answer to the linked inequality (6.1), with its exact
event hypothesis. The claimed two-sided comparison has no positive
universal constant; only the lower side is contradicted. -/
theorem no_probability_conjecture :
    ¬∃c₀ : ℝ,0<c₀∧∀(n : ℕ),0<n→∀(w : Weight (FinWord n)),FullSupport w→
      ∀(A : Set (FinWord n)),(1:ℝ)/2≤mass w A→
        (c₀*finMixNorm w)⁻¹≤mass (finProductMarginal w) A/mass w A ∧
        mass (finProductMarginal w) A/mass w A≤c₀*finMixNorm w := by
  rintro ⟨c₀,hc,H⟩
  obtain ⟨m,hm,hA,h⟩ := (fin_ratio_fail c₀ hc).exists
  have J := (H (2*m) (by omega) (finMu m) (fin_mu_full m) (finEvent m) hA).1
  exact not_lt_of_ge J h

/-- The probability-ratio upper side is trivial, unlike the lower side.
It uses only normalization and the unit diagonal of the mixing matrix. -/
theorem fin_probability_upper {n : ℕ} (u v : Weight (FinWord n)) (hv : Valid v)
    (A : Set (FinWord n)) (h : (1:ℝ)/2≤mass u A) :
    mass v A/mass u A≤2*finMixNorm u := by
  apply ratio_upper_trivial hv A h
  unfold finMixNorm
  exact Finset.le_max' _ _ (by simp [finRows])

theorem indicator_cannot_refute {n : ℕ} (u v : Weight (FinWord n)) (hu : Valid u) (hv : Valid v)
    (A : Set (FinWord n)) :
    expect u (A.indicator (fun _=>1)) ≤ 1+finMixNorm u*expect v (A.indicator (fun _=>1)) := by
  rw [←mass_eq_expect,←mass_eq_expect]
  have H : 1≤finMixNorm u := by
    unfold finMixNorm
    exact Finset.le_max' _ _ (by simp [finRows])
  have P := mul_nonneg (by linarith : 0≤finMixNorm u) (mass_nonneg hv A)
  linarith [mass_le_one hu A]

theorem fin_product_valid {n : ℕ} {u : Weight (FinWord n)} (hu : Valid u) :
    Valid (finProductMarginal u) :=
  product_valid (fun i : Fin n=>pushWeight u (fun y=>y i))
    (fun i=>push_valid hu (fun y=>y i))

theorem source_probability_upper {n : ℕ} (u : Weight (FinWord n)) (hu : Valid u)
    (A : Set (FinWord n)) (h : (1:ℝ)/2≤mass u A) :
    mass (finProductMarginal u) A/mass u A≤2*finMixNorm u :=
  fin_probability_upper u _ (fin_product_valid hu) A h

theorem source_indicator_cannot_refute {n : ℕ} (u : Weight (FinWord n)) (hu : Valid u)
    (A : Set (FinWord n)) :
    expect u (A.indicator (fun _=>1)) ≤
      1+finMixNorm u*expect (finProductMarginal u) (A.indicator (fun _=>1)) :=
  indicator_cannot_refute u _ hu (fin_product_valid hu) A

theorem fin_mu_expect_linear (m : ℕ) :
    (m:ℝ)/8≤expect (finMu m) (finPhi (m:=m)) ∧
      expect (finMu m) (finPhi (m:=m))≤m := by
  rw [fin_mu_expect]
  refine ⟨mu_phi_lower m,?_⟩
  have H := expect_mono (mu_full m).1 (phi_le_m (m:=m))
  rwa [expect_const (mu_full m).1] at H

theorem fin_mu_expect_diverges :
    Tendsto (fun m : ℕ=>expect (finMu m) (finPhi (m:=m))) atTop atTop :=
  tendsto_atTop_mono (fun m=>(fin_mu_expect_linear m).1)
    (Tendsto.atTop_div_const (by norm_num : (0:ℝ)<8) tendsto_natCast_atTop_atTop)

end

#print axioms Kontorovich.fin_mu_full
#print axioms Kontorovich.fin_nu_full
#print axioms Kontorovich.fin_marginals_fair
#print axioms Kontorovich.fin_nu_uniform
#print axioms Kontorovich.fin_nu_product
#print axioms Kontorovich.genuine_eta_max
#print axioms Kontorovich.genuine_prefix_positive
#print axioms Kontorovich.fin_suffix_transport
#print axioms Kontorovich.fin_eta_values
#print axioms Kontorovich.fin_rows_exact
#print axioms Kontorovich.delta_formula
#print axioms Kontorovich.fin_delta_transport
#print axioms Kontorovich.fin_norm
#print axioms Kontorovich.finite_mu_projective
#print axioms Kontorovich.agreement_law
#print axioms Kontorovich.fin_phi_explicit
#print axioms Kontorovich.fin_event_explicit
#print axioms Kontorovich.fin_phi_nonneg
#print axioms Kontorovich.fin_phi_lip
#print axioms Kontorovich.chernoff_fair
#print axioms Kontorovich.chernoff_bias
#print axioms Kontorovich.quantitative_fin
#print axioms Kontorovich.fin_expect_zero
#print axioms Kontorovich.fin_dep_event_one
#print axioms Kontorovich.fin_prod_event_zero
#print axioms Kontorovich.finite_ratio_explicit
#print axioms Kontorovich.fin_ratio_zero
#print axioms Kontorovich.fin_additive_fail
#print axioms Kontorovich.fin_ratio_fail
#print axioms Kontorovich.no_additive_conjecture
#print axioms Kontorovich.no_probability_conjecture
#print axioms Kontorovich.no_dimension_free_functions
#print axioms Kontorovich.fin_probability_upper
#print axioms Kontorovich.indicator_cannot_refute
#print axioms Kontorovich.fin_product_valid
#print axioms Kontorovich.source_probability_upper
#print axioms Kontorovich.source_indicator_cannot_refute
#print axioms Kontorovich.fin_mu_expect_linear
#print axioms Kontorovich.fin_mu_expect_diverges
end Kontorovich
