import Assembly

namespace GardnerSection
open MeasureTheory

noncomputable def binCoeff (j : ℕ) : ℝ := (j:ℝ)*((j:ℝ)-1)/2

noncomputable def binErr : ℕ → ℝ
  | 0 => 0
  | j+1 => 2 * binErr j + |binCoeff j|

theorem binErr_nonneg (j : ℕ) : 0 ≤ binErr j := by
  induction j with
  | zero => simp [binErr]
  | succ j ih => rw [binErr]; positivity

theorem pointwise_radial_jet (j : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    |(1+x)^j-1-(j:ℝ)*x-binCoeff j*x^2| ≤ binErr j*|x|^3 := by
  induction j with
  | zero => simp [binCoeff,binErr]
  | succ j ih =>
    let e := (1+x)^j-1-(j:ℝ)*x-binCoeff j*x^2
    have H : (1+x)^(j+1)-1-((j+1:ℕ):ℝ)*x-binCoeff (j+1)*x^2 =
        (1+x)*e + binCoeff j*x^3 := by
      simp only [pow_succ (1+x),binCoeff,Nat.cast_succ,e]
      ring
    change |(1+x)^(j+1)-1-((j+1:ℕ):ℝ)*x-binCoeff (j+1)*x^2| ≤ _
    rw [H,binErr]
    have h₀ : |1+x| ≤ 2 := (abs_add_le _ _).trans (by rw [abs_one]; linarith)
    have h₁ := mul_le_mul h₀ ih (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
    calc
      _ ≤ |(1+x)*e|+|binCoeff j*x^3| := abs_add_le _ _
      _ ≤ 2*(binErr j*|x|^3)+|binCoeff j| *|x|^3 := by
        rw [abs_mul,abs_mul,abs_pow]
        exact add_le_add h₁ le_rfl
      _ = _ := by ring

/-- Binomial remainder for the normalized spherical average, with uniform constant. -/
theorem radial_average_jet {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (j : ℕ) {Y : Ω → ℝ} {M t : ℝ}
    (hY : ∀ᵐ w ∂μ, |Y w| ≤ M) (ht : M*|t| ≤ 1)
    (iY : Integrable Y μ) (iY2 : Integrable (fun w => Y w^2) μ)
    (iV : Integrable (fun w => (1+t*Y w)^j) μ) :
    |(∫ w, (1+t*Y w)^j ∂μ)-1-(j:ℝ)*(∫ w, Y w ∂μ)*t-
      binCoeff j*(∫ w, Y w^2 ∂μ)*t^2| ≤ (binErr j*M^3)*|t|^3 := by
  have E : ∀ᵐ w ∂μ, |(1+t*Y w)^j-1-t*((j:ℝ)*Y w)-
      t^2*(binCoeff j*Y w^2)| ≤ (binErr j*M^3)*|t|^3 := by
    filter_upwards [hY] with w hw
    have htY : |t*Y w| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hw (abs_nonneg t)).trans (by rwa [mul_comm])
    have h := pointwise_radial_jet j htY
    have H : (1+t*Y w)^j-1-t*((j:ℝ)*Y w)-t^2*(binCoeff j*Y w^2) =
      (1+t*Y w)^j-1-(j:ℝ)*(t*Y w)-binCoeff j*(t*Y w)^2 := by ring
    rw [H]
    refine h.trans ?_
    rw [abs_mul, mul_pow]
    have B := pow_le_pow_left₀ (abs_nonneg _) hw 3
    calc
      _ ≤ binErr j*(|t|^3*M^3) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left B (by positivity)) (binErr_nonneg j)
      _ = _ := by ring
  have h := average_expansion μ (iY.const_mul (j:ℝ)) (iY2.const_mul (binCoeff j)) iV E
  rw [integral_const_mul,integral_const_mul] at h
  convert h using 1; ring

#print axioms radial_average_jet
end GardnerSection
