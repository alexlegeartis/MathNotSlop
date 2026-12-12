import Smooth
import Mathlib.Analysis.Calculus.Deriv.Inv

namespace BusemannCertificate
open Set intervalIntegral

noncomputable def ph (x : ℝ) : ℝ := (value R x)⁻¹
noncomputable def dh (x : ℝ) : ℝ := -value R₁ x / value R x ^ 2
noncomputable def ddh (x : ℝ) : ℝ :=
  (2 * value R₁ x ^ 2 - value R x * value R₂ x) / value R x ^ 3

theorem support_first (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) :
    HasDerivAt ph (dh x) x := by
  unfold ph dh
  convert (first_derivative x).inv (symmetric_curv x hx).1.ne' using 1 <;> rfl

theorem support_second (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) :
    HasDerivAt dh (ddh x) x := by
  have hr := (symmetric_curv x hx).1.ne'
  have p := ((second_derivative x).neg).div ((first_derivative x).pow 2)
    (pow_ne_zero 2 hr)
  unfold dh ddh
  convert p using 1 <;> try rfl
  simp only [Pi.pow_apply,Pi.neg_apply]
  field_simp
  ring

theorem support_even (x : ℝ) : ph (-x) = ph x := by simp [ph,r_even]

theorem support_curvature (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) :
    0 < ph x ∧ 0 < ph x - x*dh x ∧
      0 < ph x + (1-x^2)*ddh x - x*dh x := by
  obtain ⟨hr,ht,hm⟩ := symmetric_curv x hx
  have A : ph x - x*dh x = value T x / value R x ^ 3 := by
    rw [(curv_formula _).1]
    unfold ph dh
    field_simp
    ring
  have B : ph x + (1-x^2)*ddh x - x*dh x = value M x / value R x ^ 3 := by
    rw [(curv_formula _).2]
    unfold ph dh ddh
    field_simp
    ring
  rw [A,B]
  exact ⟨inv_pos.mpr hr,div_pos ht (pow_pos hr _),div_pos hm (pow_pos hr _)⟩

end BusemannCertificate
#print axioms BusemannCertificate.support_curvature
