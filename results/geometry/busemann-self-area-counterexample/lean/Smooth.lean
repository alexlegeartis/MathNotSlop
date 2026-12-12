import AreaIntegrand
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace BusemannCertificate
open Set

theorem r_formula (x : ℝ) :
    value R x = (405-105*x^2+315*x^4-231*x^6)/400 := by
  simp [R,value,castList,eval]
  ring

theorem r1_formula (x : ℝ) :
    value R₁ x = (-210*x+1260*x^3-1386*x^5)/400 := by
  simp [R₁,value,castList,eval]
  ring

theorem r2_formula (x : ℝ) :
    value R₂ x = (-210+3780*x^2-6930*x^4)/400 := by
  simp [R₂,value,castList,eval]
  ring

theorem first_derivative (x : ℝ) :
    HasDerivAt (value R) (value R₁ x) x := by
  have p := hasDerivAt_id x
  have h := ((((hasDerivAt_const x (405 : ℝ)).sub ((p.pow 2).const_mul 105)).add
    ((p.pow 4).const_mul 315)).sub ((p.pow 6).const_mul 231)).div_const 400
  rw [show value R = (fun y => (405-105*y^2+315*y^4-231*y^6)/400) from funext r_formula, r1_formula]
  convert h using 1 <;> try rfl
  norm_num [id] <;> ring

theorem second_derivative (x : ℝ) :
    HasDerivAt (value R₁) (value R₂ x) x := by
  have p := hasDerivAt_id x
  have h := (((p.const_mul (-210)).add ((p.pow 3).const_mul 1260)).sub
    ((p.pow 5).const_mul 1386)).div_const 400
  rw [show value R₁ = (fun y => (-210*y+1260*y^3-1386*y^5)/400) from funext r1_formula, r2_formula]
  convert h using 1 <;> try rfl
  norm_num [id] <;> ring

theorem r_even (x : ℝ) : value R (-x) = value R x := by
  rw [r_formula,r_formula]
  ring

theorem curv_formula (x : ℝ) :
    value T x = value R x ^ 2 + value R x * (x * value R₁ x) ∧
    value M x = value R x ^ 2 + 2*((1-x^2)*value R₁ x^2) -
      value R x * ((1-x^2)*value R₂ x-x*value R₁ x) := by
  simp [T,M,RZ,G_value,qx_value]

theorem symmetric_curv (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) :
    0 < value R x ∧ 0 < value T x ∧ 0 < value M x := by
  have r1odd (y : ℝ) : value R₁ (-y) = -value R₁ y := by
    rw [r1_formula,r1_formula]
    ring
  have r2even (y : ℝ) : value R₂ (-y) = value R₂ y := by
    rw [r2_formula,r2_formula]
    ring
  by_cases h : 0 ≤ x
  · exact ⟨(onUnit x h hx.2).1,(onUnit x h hx.2).2.1,(onUnit x h hx.2).2.2.1⟩
  · have H := onUnit (-x) (by linarith) (by linarith [hx.1])
    have eT : value T (-x) = value T x := by
      rw [(curv_formula _).1,(curv_formula _).1,r_even,r1odd]
      ring
    have eM : value M (-x) = value M x := by
      rw [(curv_formula _).2,(curv_formula _).2,r_even,r1odd,r2even]
      ring
    rw [r_even,eT,eM] at H
    exact ⟨H.1,H.2.1,H.2.2.1⟩

end BusemannCertificate
#print axioms BusemannCertificate.first_derivative
#print axioms BusemannCertificate.symmetric_curv
