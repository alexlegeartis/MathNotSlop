import AlmostTransitive
import Mathlib.Analysis.Quaternion

noncomputable section
namespace MaximalNorm

open scoped Quaternion

def imagLength (q : ℍ) : ℝ := Real.sqrt (q.imI^2 + q.imJ^2 + q.imK^2)

def rootPlus (q : ℍ) : ℂ := ⟨q.re, imagLength q⟩
def rootMinus (q : ℍ) : ℂ := ⟨q.re, -imagLength q⟩

lemma imagLength_sq (q : ℍ) : imagLength q ^ 2 = q.imI^2 + q.imJ^2 + q.imK^2 :=
  Real.sq_sqrt (by positivity)

lemma quat_norm_sq (q : ℍ) :
    ‖q‖^2 = q.re^2 + q.imI^2 + q.imJ^2 + q.imK^2 := by
  rw [pow_two,← Quaternion.normSq_eq_norm_mul_self]
  simp [Quaternion.normSq_def]
  ring

lemma quat_unit_parts (q : ℍ) (hq : ‖q‖ = 1) : q.re^2 + imagLength q ^ 2 = 1 := by
  have hh := quat_norm_sq q
  rw [hq] at hh
  rw [imagLength_sq]
  linarith

lemma root_unit (q : ℍ) (hq : ‖q‖ = 1) :
    ‖rootPlus q‖ = 1 ∧ ‖rootMinus q‖ = 1 := by
  constructor
  · have hh := Complex.sq_norm (rootPlus q)
    rw [Complex.normSq_apply] at hh
    change ‖rootPlus q‖^2 = q.re * q.re + imagLength q * imagLength q at hh
    have hu := quat_unit_parts q hq
    nlinarith [norm_nonneg (rootPlus q)]
  · have hh := Complex.sq_norm (rootMinus q)
    rw [Complex.normSq_apply] at hh
    change ‖rootMinus q‖^2 = q.re * q.re + (-imagLength q) * (-imagLength q) at hh
    have hu := quat_unit_parts q hq
    nlinarith [norm_nonneg (rootMinus q)]

lemma root_distance (q : ℍ) :
    ‖rootPlus q - 1‖ = ‖q - 1‖ ∧ ‖rootMinus q - 1‖ = ‖q - 1‖ := by
  have hq := quat_norm_sq (q-1)
  simp only [Quaternion.re_sub,Quaternion.re_one,Quaternion.imI_sub,Quaternion.imI_one,
    Quaternion.imJ_sub,Quaternion.imJ_one,Quaternion.imK_sub,Quaternion.imK_one,sub_zero] at hq
  have hp := Complex.sq_norm (rootPlus q-1)
  have hm := Complex.sq_norm (rootMinus q-1)
  rw [Complex.normSq_apply] at hp hm
  simp only [Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,sub_zero] at hp hm
  change ‖rootPlus q-1‖^2 = (q.re-1)*(q.re-1) + imagLength q * imagLength q at hp
  change ‖rootMinus q-1‖^2 = (q.re-1)*(q.re-1) + (-imagLength q)*(-imagLength q) at hm
  have hi := imagLength_sq q
  constructor <;> nlinarith [norm_nonneg (rootPlus q-1),norm_nonneg (rootMinus q-1),norm_nonneg (q-1)]

lemma root_sum (q : ℍ) : rootPlus q + rootMinus q = (2 * q.re : ℝ) := by
  apply Complex.ext <;> simp [rootPlus,rootMinus] <;> ring

lemma root_product (q : ℍ) (hq : ‖q‖ = 1) : rootPlus q * rootMinus q = 1 := by
  have hh := quat_unit_parts q hq
  apply Complex.ext
  · change q.re*q.re - imagLength q * (-imagLength q) = 1
    nlinarith
  · change q.re * (-imagLength q) + imagLength q*q.re = 0
    ring

lemma quaternion_quadratic (q : ℍ) (hq : ‖q‖ = 1) :
    q*q - (2 * q.re : ℝ) • q + 1 = 0 := by
  have hh := quat_norm_sq q
  rw [hq] at hh
  apply Quaternion.ext <;>
    simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul] <;>
    nlinarith

lemma unit_inverse (q : ℍ) (hq : ‖q‖ = 1) : ‖q⁻¹‖ = 1 := by
  rw [norm_inv,hq,inv_one]

lemma nonreal_unit (q : ℍ) (hq : ‖q‖ = 1)
    (h : q ≠ (1:ℍ)) (h' : q ≠ -1) :
    0 < imagLength q ∧ -1 < q.re ∧ q.re < 1 := by
  have hh := quat_norm_sq q
  rw [hq] at hh
  have hi : 0 < q.imI^2 + q.imJ^2 + q.imK^2 := by
    by_contra! hzero
    have hI : q.imI = 0 := by nlinarith
    have hJ : q.imJ = 0 := by nlinarith
    have hK : q.imK = 0 := by nlinarith
    have hre : q.re = 1 ∨ q.re = -1 := by
      have hh' : q.re^2 = 1 := by nlinarith
      have hh2 : q.re ^ 2 = (1:ℝ) ^ 2 := by nlinarith
      exact (sq_eq_sq_iff_eq_or_eq_neg).mp hh2
    rcases hre with hre|hre
    · apply h
      apply Quaternion.ext <;> simp [hre,hI,hJ,hK]
    · apply h'
      apply Quaternion.ext <;> simp [hre,hI,hJ,hK]
  exact ⟨Real.sqrt_pos.2 hi,by nlinarith,by nlinarith⟩

end MaximalNorm

