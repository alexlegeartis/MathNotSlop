import IntegralFinite
namespace BN
open Polynomial Set MeasureTheory
open scoped Interval

theorem integral_from_endpoint_gap (P Q : Polynomial ℝ) (a b U L : ℝ)
    (hab : a<b) (hU : 0<U) (hUL : U<L)
    (hP : L < |P.derivative.eval a|)
    (hQ : ∀ x∈Icc a b, |Q.derivative.eval x|≤U) :
    ∃ p : Nat, 0<p ∧ Phi (fun t : ℝ => t^p) ∧
      (∫ x in a..b, energy p Q x)< ∫ x in a..b, energy p P x := by
  let f : ℝ→ℝ := fun x => |P.derivative.eval x|
  have hf : Continuous f := P.derivative.continuous.abs
  have hfa : L<f a := hP
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x:=a)) (f a-L) (sub_pos.mpr hfa)
  let d := min ((b-a)/2) (δ/2)
  have hdpos : 0<d := by dsimp [d]; exact lt_min (by positivity) (by positivity)
  have hd₁ : d≤(b-a)/2 := min_le_left _ _
  have hd₂ : d≤δ/2 := min_le_right _ _
  have had : a<a+d := by linarith
  have hdb : a+d≤b := by linarith
  have hl : ∀ x∈Icc a (a+d), L≤|P.derivative.eval x| := by
    intro x hx
    have H : dist x a<δ := by
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hx.1)]
      linarith [hx.2]
    have H' := hd H
    rw [Real.dist_eq] at H'
    exact le_of_lt (by linarith [(abs_lt.mp H').1])
  obtain ⟨p,hp⟩ := pow_unbounded_of_one_lt ((b-a)/d) ((one_lt_div hU).mpr hUL)
  have hpp : 0<p := by
    by_contra! h
    have he : p=0 := by omega
    rw [he,pow_zero] at hp
    have H := (div_lt_iff₀ hdpos).mp hp
    linarith
  rw [div_pow] at hp
  have hpow : 0<U^p := pow_pos hU _
  have hp' : (b-a)*U^p<d*L^p := by
    have H := (lt_div_iff₀ hpow).mp hp
    have H' := mul_lt_mul_of_pos_right H hdpos
    calc
      _ = ((b-a)/d*U^p)*d := by field_simp
      _ < L^p*d := H'
      _ = _ := mul_comm _ _
  have hupper : (∫ x in a..b, energy p Q x)≤(b-a)*U^p := by
    calc
      _ ≤ ∫ _ in a..b, U^p := by
        apply intervalIntegral.integral_mono_on hab.le (energy_integrable p Q _ _)
          (continuous_const.intervalIntegrable _ _)
        intro x hx
        exact pow_le_pow_left₀ (abs_nonneg _) (hQ x hx) _
      _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul]
  have hlower : d*L^p≤∫ x in a..a+d, energy p P x := by
    calc
      _ = ∫ _ in a..a+d, L^p := by rw [intervalIntegral.integral_const,smul_eq_mul]; ring
      _ ≤ _ := by
        apply intervalIntegral.integral_mono_on had.le (continuous_const.intervalIntegrable _ _)
          (energy_integrable p P _ _)
        intro x hx
        exact pow_le_pow_left₀ (by linarith) (hl x hx) _
  have hsub : (∫ x in a..a+d, energy p P x)≤∫ x in a..b, energy p P x := by
    apply intervalIntegral.integral_mono_interval le_rfl had.le hdb
      (Filter.Eventually.of_forall fun x=> pow_nonneg (abs_nonneg _) _)
      (energy_integrable p P _ _)
  refine ⟨p,hpp,⟨?_,convexOn_pow p⟩,?_⟩
  · intro x hx y hy hxy
    exact pow_lt_pow_left₀ hxy hx (Nat.ne_of_gt hpp)
  · exact lt_of_le_of_lt hupper (lt_of_lt_of_le hp' (hlower.trans hsub))

#print axioms integral_from_endpoint_gap
end BN
