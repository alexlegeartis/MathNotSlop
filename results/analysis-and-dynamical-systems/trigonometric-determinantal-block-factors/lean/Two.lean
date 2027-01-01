module
public import ExpPoly
@[expose] public section
open scoped Matrix ComplexConjugate BigOperators
open Matrix Finset
namespace TDBF

theorem rFin_zero : rFin 0 0=w := by
  have he : (0:Fin (2+0))=plusI 0 := by decide
  rw [he,rFin_plus]
theorem rFin_one : rFin 0 1=wbar := by
  have he : (1:Fin (2+0))=minusI 0 := by decide
  rw [he,rFin_minus]

noncomputable def geomTwo (n : ℕ) : ℂ := ∑ a∈range (2+n),(w^2)^a

theorem two_left (n : ℕ) : gram (rFin 0) n 1 0=geomTwo n := by
  rw [gram_entry,rFin_zero,rFin_one,wbar_conj,Complex.conj_conj]
  simp [geomTwo,pow_two]
theorem two_right (n : ℕ) : gram (rFin 0) n 0 1=conj (geomTwo n) := by
  rw [gram_entry,rFin_zero,rFin_one,wbar_conj]
  simp [geomTwo,map_sum,map_pow,pow_two]
theorem two_denom : denom 0=(‖1-w^2‖^2:ℝ) := by
  have h : (VandTop (rFin 0)).det=wbar-w := by
    rw [Matrix.det_fin_two]
    simp [VandTop,rFin_zero,rFin_one]
  rw [denom,h,←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq]
  have hmul : w*(wbar-w)=1-w^2 := by rw [mul_sub,w_prod,pow_two]
  have hn := congrArg norm hmul
  rw [norm_mul,w_norm,one_mul] at hn
  rw [hn]

theorem two_det (n : ℕ) : (gram (rFin 0) n).det =
    ((2+n:ℕ):ℂ)^2 - (‖geomTwo n‖^2:ℝ) := by
  rw [Matrix.det_fin_two,gram_diag _ (rFin_unit 0),gram_diag _ (rFin_unit 0),
    two_left,two_right,←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,pow_two]
  simp [pow_two]

/-- Exact degree-two consecutive-ones probability, including N=0. -/
theorem degree_two_run (n : ℕ) :
    run 0 n=(16:ℂ)⁻¹^n *
      (((2+n:ℕ):ℂ)^2-(‖geomTwo n‖^2:ℝ))/(‖1-w^2‖^2:ℝ) := by
  rw [run_gram,two_det]
  change ((4:ℂ)^(2+0))⁻¹^n * _ / denom 0 = _
  rw [two_denom]
  norm_num

#print axioms TDBF.degree_two_run
end TDBF
