import Base
namespace Synge
lemma exp_phase (n j : ℕ) (w : ℂ) :
    Complex.exp (Complex.I * (x (n+j)+w)/(4:ℂ)^j) =
      Complex.exp (Complex.I * ((4*Real.pi/3:ℝ):ℂ)) *
      Complex.exp (Complex.I * w/(4:ℂ)^j) := by
  have hn : (4:ℂ)^j ≠ 0 := pow_ne_zero _ (by norm_num)
  have he : x (n+j) = x n * (4:ℂ)^j := by unfold x; rw [pow_add,mul_assoc]
  rw [he,show Complex.I * (x n * (4:ℂ)^j+w)/(4:ℂ)^j =
    Complex.I*x n + Complex.I*w/(4:ℂ)^j by field_simp <;> ring,Complex.exp_add]
  obtain ⟨k,hk⟩ := x_eq n
  have hh : Complex.I*x n = Complex.I*((4*Real.pi/3:ℝ):ℂ) +
      ((2*k:ℕ):ℂ)*(2*(Real.pi:ℂ)*Complex.I) := by
    rw [hk]
    push_cast
    ring
  rw [hh,Complex.exp_add,Complex.exp_nat_mul_two_pi_mul_I,mul_one]
end Synge
