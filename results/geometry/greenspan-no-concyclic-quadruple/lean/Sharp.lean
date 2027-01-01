import Base
namespace Greenspan
theorem sharp_coords {b : ℝ} (hb : 1/3 < b) (hb1 : b < 1) :
    ∃ c s : ℝ, 0 < c ∧ c < 1 ∧ 0 < s ∧ s^2+c^2=1 ∧
      1-b*(s*s-c*c) = c*(1+b) := by
  let c := (1-b)/(2*b)
  have bp : 0 < 2*b := by linarith
  have hc : 0 < c := div_pos (by linarith) bp
  have hc1 : c < 1 := (div_lt_iff₀ bp).mpr (by linarith)
  have h : 0 < 1-c^2 := by nlinarith
  refine ⟨c,Real.sqrt (1-c^2),hc,hc1,Real.sqrt_pos.mpr h,?_,?_⟩
  · rw [Real.sq_sqrt h.le]; ring
  rw [← sq,Real.sq_sqrt h.le]
  have bn : b ≠ 0 := by linarith
  unfold c
  field_simp
  <;> ring

theorem sharp_mid {b s c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (h : 1-b*(s*s-c*c) = c*(1+b)) :
    G b ⟨s,c⟩ + G b ⟨-s,c⟩ = G b Complex.I + G b Complex.I := by
  have h₁ : den b ⟨s,c⟩ = c*(1+b) := by
    simpa [den,pow_two,Complex.mul_re] using h
  have h₂ : den b ⟨-s,c⟩ = c*(1+b) := by
    simpa [den,pow_two,Complex.mul_re] using h
  have h₃ : den b Complex.I = 1+b := by simp [den]
  unfold G
  rw [h₁,h₂,h₃]
  apply Prod.ext
  · change (a b/(c*(1+b))) • (⟨s,c⟩:ℂ) + (a b/(c*(1+b))) • (⟨-s,c⟩:ℂ) =
      (a b/(1+b)) • Complex.I + (a b/(1+b)) • Complex.I
    apply Complex.ext
    · simp only [Complex.add_re,Complex.smul_re,smul_eq_mul,Complex.I_re]
      ring
    · simp only [Complex.add_im,Complex.smul_im,smul_eq_mul,Complex.I_im]
      field_simp [hc.ne', (by linarith : 1+b ≠ 0)]
      <;> ring
  · simp [pow_two,Complex.mul_im] <;> ring
end Greenspan
