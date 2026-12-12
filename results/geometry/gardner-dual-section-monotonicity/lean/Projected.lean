import Mean

namespace GardnerSection
open MeasureTheory

noncomputable def poly (n j q : ℝ) :=
  cA j * q^2 + cB n * q + cC n j

theorem poly_mean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {q : Ω → ℝ} {n j : ℝ}
    (hn : 1 < n) (hj : 0 < j) (i1 : Integrable q μ)
    (i2 : Integrable (fun w => q w ^ 2) μ)
    (h1 : ∫ w, q w ∂μ = m1 n j)
    (h2 : ∫ w, q w ^ 2 ∂μ = m2 n j) :
    ∫ w, poly n j (q w) ∂μ = 0 := by
  simp only [poly]
  have f₁ := i1.const_mul (cB n)
  have f₂ := i2.const_mul (cA j)
  have fc : Integrable (fun _ : Ω => cC n j) μ := integrable_const _
  have f₂₁ := integral_add f₂ f₁
  have fall := integral_add (f₂.add f₁) fc
  simp only [Pi.add_apply] at f₂₁ fall
  rw [fall, f₂₁, integral_const_mul, integral_const_mul, h2, h1]
  simp [integral_const]
  unfold cA cB cC m1 m2
  have hn0 : n ≠ 0 := by positivity
  have hn2 : n+2 ≠ 0 := by positivity
  have hn4 : n+4 ≠ 0 := by positivity
  have hj2 : j+2 ≠ 0 := by positivity
  field_simp [hn0,hn2,hn4,hj2]
  ring

theorem poly_sq_mean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {q : Ω → ℝ} {n j : ℝ}
    (i1 : Integrable q μ) (i2 : Integrable (fun w => q w ^ 2) μ)
    (i3 : Integrable (fun w => q w ^ 3) μ)
    (i4 : Integrable (fun w => q w ^ 4) μ)
    (h1 : ∫ w, q w ∂μ = m1 n j)
    (h2 : ∫ w, q w ^ 2 ∂μ = m2 n j)
    (h3 : ∫ w, q w ^ 3 ∂μ = m3 n j)
    (h4 : ∫ w, q w ^ 4 ∂μ = m4 n j) :
    ∫ w, (poly n j (q w))^2 ∂μ = sqmom n j := by
  let a := cA j
  let b := cB n
  let c := cC n j
  have H (w : Ω) : (poly n j (q w))^2 =
    a^2*q w^4+2*a*b*q w^3+(b^2+2*a*c)*q w^2+2*b*c*q w+c^2 := by
    change (a*(q w)^2+b*q w+c)^2 = _
    ring
  simp only [H]
  have g4 := i4.const_mul (a^2)
  have g3 := i3.const_mul (2*a*b)
  have g2 := i2.const_mul (b^2+2*a*c)
  have g1 := i1.const_mul (2*b*c)
  have fc : Integrable (fun _ : Ω => c^2) μ := integrable_const _
  have f43 := integral_add g4 g3
  have f432 := integral_add (g4.add g3) g2
  have f4321 := integral_add ((g4.add g3).add g2) g1
  have fall := integral_add (((g4.add g3).add g2).add g1) fc
  simp only [Pi.add_apply] at f43 f432 f4321 fall
  rw [fall, f4321, f432, f43, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, h4,h3,h2,h1]
  simp [integral_const]
  try rfl

#print axioms poly_mean
#print axioms poly_sq_mean
end GardnerSection
