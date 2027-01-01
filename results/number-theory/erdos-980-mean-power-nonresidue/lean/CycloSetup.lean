import LiftSign
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.RingTheory.RootsOfUnity.Complex

namespace Erd980

open Polynomial

noncomputable def canonicalXi (M : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / M)

lemma canonicalXi_primitive {M : ℕ} (hM : M≠0) : IsPrimitiveRoot (canonicalXi M) M :=
  Complex.isPrimitiveRoot_exp M hM

lemma cyclo_primitive {M : ℕ} {ξ : ℂ} (hξ : IsPrimitiveRoot ξ M) :
    IsPrimitiveRoot (⟨ξ,cyclo_root_mem ξ⟩ : cyclo ξ) M :=
  hξ.of_map_of_injective (algebraMap (cyclo ξ) ℂ).injective

lemma cyclo_extension {M : ℕ} [NeZero M] {ξ : ℂ} (hξ : IsPrimitiveRoot ξ M) :
    IsCyclotomicExtension {M} ℚ (cyclo ξ) := (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin M ℚ ℂ (cyclo ξ) hξ).mpr rfl

lemma cyclo_finite {M : ℕ} [NeZero M] {ξ : ℂ} (hξ : IsPrimitiveRoot ξ M) :
    FiniteDimensional ℚ (cyclo ξ) := by
  letI := cyclo_extension hξ
  exact IsCyclotomicExtension.finiteDimensional {M} ℚ (cyclo ξ)

lemma cyclo_abelian {M : ℕ} [NeZero M] {ξ : ℂ} (hξ : IsPrimitiveRoot ξ M) :
    IsAbelianGalois ℚ (cyclo ξ) := by
  letI := cyclo_extension hξ
  exact IsCyclotomicExtension.isAbelianGalois {M} ℚ (cyclo ξ)

lemma cyclo_aut_card {M : ℕ} [NeZero M] {ξ : ℂ} (hξ : IsPrimitiveRoot ξ M) :
    Nat.card (cyclo ξ ≃ₐ[ℚ] cyclo ξ) = Nat.totient M := by
  letI := cyclo_extension hξ
  letI := cyclo_finite hξ
  letI := cyclo_abelian hξ
  rw [IsGalois.card_aut_eq_finrank]
  exact IsCyclotomicExtension.finrank (cyclo ξ) (cyclotomic.irreducible_rat (NeZero.pos M))

lemma cyclo_tau_exists {M a : ℕ} [NeZero M] {ξ : ℂ} (hξ : IsPrimitiveRoot ξ M) (ha : Nat.Coprime a M) :
    ∃ τ : cyclo ξ ≃ₐ[ℚ] cyclo ξ, τ ⟨ξ,cyclo_root_mem ξ⟩ = ⟨ξ,cyclo_root_mem ξ⟩^a := by
  letI := cyclo_extension hξ
  let μ : cyclo ξ := ⟨ξ,cyclo_root_mem ξ⟩
  have hμ : IsPrimitiveRoot μ M := cyclo_primitive hξ
  have hμa := hμ.pow_of_coprime a ha
  have hirr := cyclotomic.irreducible_rat (NeZero.pos M)
  have hmin := (hμ.minpoly_eq_cyclotomic_of_irreducible hirr).symm.trans (hμa.minpoly_eq_cyclotomic_of_irreducible hirr)
  refine ⟨(hμ.powerBasis ℚ).equivOfMinpoly (hμa.powerBasis ℚ) hmin,?_⟩
  have h := (hμ.powerBasis ℚ).equivOfMinpoly_gen (hμa.powerBasis ℚ) hmin
  simpa only [IsPrimitiveRoot.powerBasis_gen] using h

/-- The selected common-root primitive dth root is fixed by σ_a whenever d|a−1. -/
lemma fixed_divisor_root {M a d : ℕ} [NeZero M] {ξ : ℂ} (hξ : IsPrimitiveRoot ξ M)
    (ha : 0<a) (hdM : d∣M) (hda : d∣a-1) {τ : cyclo ξ ≃ₐ[ℚ] cyclo ξ}
    (hτ : τ ⟨ξ,cyclo_root_mem ξ⟩ = ⟨ξ,cyclo_root_mem ξ⟩^a) :
    ∃ ζ : cyclo ξ, IsPrimitiveRoot ζ d ∧ τ ζ = ζ := by
  let μ : cyclo ξ := ⟨ξ,cyclo_root_mem ξ⟩
  have hμ : IsPrimitiveRoot μ M := cyclo_primitive hξ
  obtain ⟨e,he⟩ := hdM
  have hroot : IsPrimitiveRoot (μ^e) d := hμ.pow (NeZero.pos M) (by rwa [mul_comm] at he)
  obtain ⟨n,hn⟩ := hda
  have ha' : a = 1+d*n := by omega
  refine ⟨μ^e,hroot,?_⟩
  rw [map_pow,show τ μ = μ^a from hτ,← pow_mul,mul_comm a e,pow_mul,ha',pow_add,pow_one,pow_mul,hroot.pow_eq_one,one_pow,mul_one]

end Erd980
