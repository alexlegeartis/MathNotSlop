import AllPrimes
import Mathlib.FieldTheory.Galois.Abelian
import Mathlib.Analysis.Complex.Basic

namespace Erd980

open scoped IsMulCommutative

variable (F : IntermediateField ℚ ℂ) [IsAbelianGalois ℚ F] [FiniteDimensional ℚ F]

/-- Every conjugate of a real element of an abelian subfield of C is real.
This follows by restricting complex conjugation and commuting automorphisms. -/
lemma real_conjugate (x : F) (hx : (x : ℂ).im = 0) (σ : F ≃ₐ[ℚ] F) :
    ((σ x : F) : ℂ).im = 0 := by
  let c : ℂ ≃ₐ[ℚ] ℂ := Complex.conjAe.restrictScalars ℚ
  let τ : F ≃ₐ[ℚ] F := c.restrictNormal F
  have hτ : ∀ y : F, ((τ y : F) : ℂ) = star (y : ℂ) := by
    intro y
    exact AlgEquiv.restrictNormal_commutes c F y
  have hxτ : τ x = x := Subtype.ext ((hτ x).trans (Complex.conj_eq_iff_im.mpr hx))
  have he : τ * σ = σ * τ := mul_comm _ _
  have he' : τ (σ x) = σ (τ x) := congrArg (fun (t : F ≃ₐ[ℚ] F) => t x) he
  rw [hxτ] at he'
  exact Complex.conj_eq_iff_im.mp ((hτ (σ x)).symm.trans (congrArg Subtype.val he'))

lemma real_pow_eq (x : F) (hx : (x : ℂ).im = 0) (σ : F ≃ₐ[ℚ] F)
    {d : ℕ} {r : ℚ} (h : x^d = algebraMap ℚ F r) :
    (((σ x : F) : ℂ).re)^d = ((x : ℂ).re)^d := by
  have hσ : (σ x)^d = x^d := by rw [← map_pow, h, AlgEquiv.commutes]
  have hC : (((σ x : F) : ℂ))^d = ((x : ℂ))^d := by
    exact congrArg (algebraMap F ℂ) hσ
  have hrealx := Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hx)
  have hrealσ := Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (real_conjugate F x hx σ))
  rw [← hrealx, ← hrealσ, ← Complex.ofReal_pow, ← Complex.ofReal_pow] at hC
  exact Complex.ofReal_injective hC

/-- A real radical of odd degree in an abelian extension is rational. -/
lemma odd_radical_rational (x : F) (hx : (x : ℂ).im = 0) {d : ℕ} {r : ℚ}
    (hd : Odd d) (h : x^d = algebraMap ℚ F r) : ∃ t : ℚ, x = algebraMap ℚ F t := by
  have hfix : ∀ σ : F ≃ₐ[ℚ] F, σ x = x := by
    intro σ
    have he := hd.pow_injective (R := ℝ) (real_pow_eq F x hx σ h)
    apply Subtype.ext
    apply Complex.ext he
    rw [real_conjugate F x hx σ, hx]
  obtain ⟨t,ht⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) (E := F) x).mpr hfix
  exact ⟨t,ht.symm⟩

/-- For every even-degree real radical in an abelian extension, its square is rational. -/
lemma even_radical_square_rational (x : F) (hx : (x : ℂ).im = 0) {e : ℕ} {r : ℚ}
    (he : e ≠ 0) (h : x^(2*e) = algebraMap ℚ F r) : ∃ t : ℚ, x^2 = algebraMap ℚ F t := by
  have hfix : ∀ σ : F ≃ₐ[ℚ] F, σ (x^2) = x^2 := by
    intro σ
    have hh := real_pow_eq F x hx σ h
    rw [pow_mul,pow_mul] at hh
    have heq : (((σ x : F) : ℂ).re)^2 = ((x : ℂ).re)^2 :=
      (pow_left_inj₀ (sq_nonneg _) (sq_nonneg _) he).mp hh
    rw [map_pow]
    apply Subtype.ext
    have hrealx := Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hx)
    have hrealσ := Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (real_conjugate F x hx σ))
    change ((σ x : F) : ℂ)^2 = (x : ℂ)^2
    rw [← hrealx, ← hrealσ, ← Complex.ofReal_pow, ← Complex.ofReal_pow, heq]
  obtain ⟨t,ht⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) (E := F) (x^2)).mpr hfix
  exact ⟨t,ht.symm⟩

end Erd980
