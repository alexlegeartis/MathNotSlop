import Spectrum
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
open scoped BigOperators ComplexConjugate ENNReal
open MeasureTheory Set
namespace Codiff
noncomputable section

instance : MeasurableSpace Circle := borel Circle
instance : BorelSpace Circle := ⟨rfl⟩

def haarCircle : Measure Circle :=
  ((Measure.haar : Measure Circle) univ)⁻¹ • (Measure.haar : Measure Circle)

instance : IsProbabilityMeasure haarCircle := by
  constructor
  unfold haarCircle
  rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel]
  · exact Measure.measure_univ_ne_zero.mpr (NeZero.ne _)
  · exact (measure_lt_top _ _).ne

instance : Measure.IsMulLeftInvariant haarCircle := by
  unfold haarCircle
  infer_instance

theorem circle_cont_coe : Continuous ((↑) : Circle→ℂ) := continuous_subtype_val

theorem cont_monomial (h : ℤ) : Continuous (fun z : Circle => (z:ℂ)^h) := by
  simp_rw [←Circle.coe_zpow]
  exact circle_cont_coe.comp (continuous_id.zpow h)

theorem cont_sqpoly {m : ℕ} (u : Vec m) : Continuous (fun z : Circle => sqpoly u (z:ℂ)) := by
  unfold sqpoly poly
  apply Complex.continuous_normSq.comp
  apply continuous_finsetSum
  intro k hk
  exact continuous_const.mul (circle_cont_coe.pow _)

theorem int_monomial (μ : Measure Circle) [IsFiniteMeasure μ] (h : ℤ) :
    Integrable (fun z : Circle => (z:ℂ)^h) μ :=
  (cont_monomial h).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem int_sqMoment (μ : Measure Circle) [IsFiniteMeasure μ] {m : ℕ} (u : Vec m) (h : ℤ) :
    Integrable (fun z : Circle => (sqpoly u (z:ℂ):ℂ)*(z:ℂ)^h) μ := by
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
  exact (Complex.continuous_ofReal.comp (cont_sqpoly u)).mul (cont_monomial h)

theorem sqMoment (μ : Measure Circle) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]
    {m : ℕ} (u : Vec m) (h : ℕ) :
    (∫ z : Circle, (sqpoly u (z:ℂ):ℂ)*(z:ℂ)^(h:ℤ) ∂μ)=lag u h := by
  let f (i j : Fin (m+1)) (z : Circle) : ℂ :=
    (u i*conj (u j))*(z:ℂ)^((i.val:ℤ)-j.val+h)
  have he (z : Circle) : (sqpoly u (z:ℂ):ℂ)*(z:ℂ)^(h:ℤ) = ∑ i,∑ j, f i j z := by
    rw [expand_sqpoly u (z:ℂ) (Circle.normSq_coe z),Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    unfold f
    rw [zpow_add₀ (Circle.coe_ne_zero z),mul_assoc]
  have hi (i j) : Integrable (f i j) μ :=
    (int_monomial μ _).const_mul _
  calc
    _ = ∫ z : Circle, ∑ i,∑ j, f i j z ∂μ := integral_congr_ae (Filter.Eventually.of_forall he)
    _ = ∑ i : Fin (m+1), ∫ z : Circle, ∑ j : Fin (m+1), f i j z ∂μ := by
      exact integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))
    _ = ∑ i : Fin (m+1), ∑ j : Fin (m+1), ∫ z : Circle, f i j z ∂μ := by
      apply Finset.sum_congr rfl
      intro i hi'
      exact integral_finsetSum _ (fun j _ => hi i j)
    _ = _ := by
      rw [←extract_lag u h]
      apply Finset.sum_congr rfl
      intro i hi'
      apply Finset.sum_congr rfl
      intro j hj
      unfold f
      rw [integral_const_mul,←momentZ,orth]
      by_cases hh : i.val+h=j.val
      · rw [if_pos hh,if_pos (by omega),mul_one]
      · rw [if_neg hh,if_neg (by omega),mul_zero]

theorem moment_neg (μ : Measure Circle) (h : ℤ) :
    momentZ μ (-h)=conj (momentZ μ h) := by
  unfold momentZ
  rw [←integral_conj]
  apply integral_congr_ae
  filter_upwards [] with z
  rw [←Circle.coe_zpow,←Circle.coe_zpow,zpow_neg,Circle.coe_inv_eq_conj]

def density {m L : ℕ} (t : Fin L→ℝ) (v : Fin L→Vec m) (z : Circle) : ℝ :=
  ∑ l, t l * sqpoly (v l) (z:ℂ)

theorem density_nonneg {m L : ℕ} {t : Fin L→ℝ} {v : Fin L→Vec m}
    (ht : ∀ l, 0≤t l) (z : Circle) : 0≤density t v z :=
  Finset.sum_nonneg fun l _ => mul_nonneg (ht l) (sqpoly_nonneg _ _)

theorem cont_density {m L : ℕ} (t : Fin L→ℝ) (v : Fin L→Vec m) :
    Continuous (density t v) := by
  unfold density
  exact continuous_finsetSum _ fun l _ => continuous_const.mul (cont_sqpoly _)

theorem finite_density {m L : ℕ} (t : Fin L→ℝ) (v : Fin L→Vec m) :
    IsFiniteMeasure (spectral haarCircle (density t v)) := by
  exact isFiniteMeasure_withDensity_ofReal
    (((cont_density t v).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      : Integrable (density t v) haarCircle).hasFiniteIntegral)

theorem density_lag {m L : ℕ} (t : Fin L→ℝ) (v : Fin L→Vec m)
    (ht : ∀ l,0≤t l) (h : ℕ) :
    momentZ (spectral haarCircle (density t v)) (h:ℤ) = ∑ l, (t l:ℂ)*lag (v l) h := by
  rw [density_moment haarCircle (density t v) (cont_density _ _).measurable (density_nonneg ht)]
  have he (z : Circle) : (density t v z:ℂ)*(z:ℂ)^(h:ℤ) =
      ∑ l, (t l:ℂ)*((sqpoly (v l) (z:ℂ):ℂ)*(z:ℂ)^(h:ℤ)) := by
    unfold density
    simp [Complex.ofReal_sum,Finset.sum_mul,mul_assoc]
  rw [integral_congr_ae (Filter.Eventually.of_forall he),
    integral_finsetSum _ (fun l _ => (int_sqMoment haarCircle (v l) (h:ℤ)).const_mul _)]
  apply Finset.sum_congr rfl
  intro l hl
  rw [integral_const_mul,sqMoment]

end
end Codiff
