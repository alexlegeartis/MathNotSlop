import TensorHeat
open scoped ENNReal NNReal Topology BigOperators
open MeasureTheory Filter Set
namespace BCI
noncomputable section
/-- Extended integral of the actual p-th power of the absolute value. -/
def powerMass {X : Type} [MeasureSpace X] (p : ℝ) (f : X→ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (|f x|^p)
theorem eG_power {t p : ℝ} (ht : 0 < t) (x : ℝ) :
    (eG t x)^p = ((Real.sqrt (q 1 t))⁻¹)^p * Real.exp (-(p/q 1 t)*x^2) := by
  unfold eG
  rw [Real.mul_rpow (by positivity) (Real.exp_nonneg _), ← Real.exp_mul]
  congr 2
  ring
theorem eG_power_integrable {t p : ℝ} (ht : 0 < t) (hp : 0 < p) :
    Integrable (fun x : ℝ => (eG t x)^p) volume := by
  simp_rw [eG_power (p:=p) ht]
  exact (integrable_exp_neg_mul_sq (show 0 < p/q 1 t by positivity [q_pos (r:=(1:ℝ)) ht.le])).const_mul _
theorem eG_power_integral {t p : ℝ} (ht : 0 < t) (hp : 0 < p) :
    ∫ x : ℝ, (eG t x)^p =
      ((Real.sqrt (q 1 t))⁻¹)^p * Real.sqrt (Real.pi/(p/q 1 t)) := by
  simp_rw [eG_power (p:=p) ht]
  rw [integral_const_mul, integral_gaussian]
theorem eG_power_integral_pos {t p : ℝ} (ht : 0 < t) (hp : 0 < p) :
    0 < ∫ x : ℝ, (eG t x)^p := by
  rw [eG_power_integral ht hp]
  positivity [q_pos (r:=(1:ℝ)) ht.le]
theorem rpow_finset_prod {ι : Type} (s : Finset ι) (f : ι→ℝ) (p : ℝ)
    (hf : ∀ i, 0 ≤ f i) : (∏ i ∈ s, f i)^p = ∏ i ∈ s, (f i)^p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,
      Real.mul_rpow (hf i) (Finset.prod_nonneg (fun j _ => hf j)),ih]
theorem phi_power {d : ℕ} {t p : ℝ} (ht : 0 < t) (x : Fin d→ℝ) :
    |phi d t x|^p = ∏ i, (eG t (x i))^p := by
  rw [abs_of_pos (phi_pos d ht x)]
  unfold phi
  exact rpow_finset_prod _ _ _ (fun i => (eG_pos ht (x i)).le)
theorem phi_power_integrable (d : ℕ) {t p : ℝ} (ht : 0 < t) (hp : 0 < p) :
    Integrable (fun x : Fin d→ℝ => |phi d t x|^p) volume := by
  simp_rw [phi_power (p:=p) ht]
  exact Integrable.fintype_prod (f := fun (_ : Fin d) (x : ℝ) => (eG t x)^p)
    (μ := fun _ => volume) (fun _ => eG_power_integrable ht hp)
theorem phi_power_mass_eq (d : ℕ) {t p : ℝ} (ht : 0 < t) (hp : 0 < p) :
    powerMass p (phi d t) = ENNReal.ofReal ((∫ x : ℝ, (eG t x)^p)^d) := by
  unfold powerMass
  rw [← ofReal_integral_eq_lintegral_ofReal (phi_power_integrable d ht hp)
      (ae_of_all _ fun x => Real.rpow_nonneg (abs_nonneg _) _)]
  simp_rw [phi_power (p:=p) ht]
  rw [integral_fintype_prod_volume_eq_pow (fun x : ℝ => (eG t x)^p),Fintype.card_fin]
theorem phi_power_mass_pos (d : ℕ) {t p : ℝ} (ht : 0 < t) (hp : 0 < p) :
    0 < powerMass p (phi d t) := by
  rw [phi_power_mass_eq d ht hp]
  exact ENNReal.ofReal_pos.mpr (pow_pos (eG_power_integral_pos ht hp) _)
theorem phi_power_mass_finite (d : ℕ) {t p : ℝ} (ht : 0 < t) (hp : 0 < p) :
    powerMass p (phi d t) < ∞ := by
  rw [phi_power_mass_eq d ht hp]
  exact ENNReal.ofReal_lt_top
end
end BCI
