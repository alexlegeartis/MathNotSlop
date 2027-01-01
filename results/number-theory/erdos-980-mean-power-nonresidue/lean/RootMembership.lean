import Valuations
import Mathlib.NumberTheory.Cyclotomic.Basic

namespace Erd980

open Complex Finset
open scoped BigOperators

noncomputable def positiveRoot (r : ℚ) (d : ℕ) : ℂ :=
  (((r : ℝ)^((d : ℝ)⁻¹) : ℝ) : ℂ)

lemma positiveRoot_pow {r : ℚ} (hr : 0 < r) {d : ℕ} (hd : d ≠ 0) :
    positiveRoot r d ^ d = (r : ℂ) := by
  rw [positiveRoot, ← Complex.ofReal_pow, Real.rpow_inv_natCast_pow (by exact_mod_cast hr.le) hd]
  norm_cast

lemma positiveRoot_im (r : ℚ) (d : ℕ) : (positiveRoot r d).im = 0 := by simp [positiveRoot]

lemma positiveRoot_pos {r : ℚ} (hr : 0 < r) (d : ℕ) : 0 < (positiveRoot r d).re := by
  simp only [positiveRoot, Complex.ofReal_re]
  exact Real.rpow_pos_of_pos (by exact_mod_cast hr) _

lemma positiveRoot_ne_zero {r : ℚ} (hr : 0 < r) (d : ℕ) : positiveRoot r d ≠ 0 := by
  intro h
  have hp := positiveRoot_pos hr d
  rw [h, Complex.zero_re] at hp
  exact lt_irrefl _ hp

lemma positiveRoot_unique {r : ℚ} (hr : 0 < r) {d : ℕ} (hd : d ≠ 0)
    {x : ℂ} (hxim : x.im = 0) (hxpos : 0 ≤ x.re) (hxpow : x ^ d = (r : ℂ)) :
    x = positiveRoot r d := by
  have hC : x^d = positiveRoot r d ^d := hxpow.trans (positiveRoot_pow hr hd).symm
  have hrealx := Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hxim)
  have hrealβ := Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (positiveRoot_im r d))
  rw [← hrealx, ← hrealβ, ← Complex.ofReal_pow, ← Complex.ofReal_pow] at hC
  have he := (pow_left_inj₀ hxpos (positiveRoot_pos hr d).le hd).mp (Complex.ofReal_injective hC)
  exact Complex.ext he (by rw [hxim, positiveRoot_im])

/-- Kummer relation in the actual field, not a symbolic relation supplied as input. -/
def Relation (F : IntermediateField ℚ ℂ) (d : ℕ) {j : ℕ} (q : Fin j → ℕ) (u : Fin j → ℕ) : Prop :=
  ∃ x : F, x^d = algebraMap ℚ F (primeProduct q u)

/-- When all dth roots of unity are present, arbitrary roots may be replaced by
the positive real radical. -/
lemma relation_iff_positiveRoot_mem (F : IntermediateField ℚ ℂ) {d : ℕ} {ζ : ℂ}
    (hd : d ≠ 0) (hζ : IsPrimitiveRoot ζ d) (hζF : ζ ∈ F) {j : ℕ} {q : Fin j → ℕ}
    (hq : ∀ i, (q i).Prime) (u : Fin j → ℕ) :
    Relation F d q u ↔ positiveRoot (primeProduct q u) d ∈ F := by
  letI : NeZero d := ⟨hd⟩
  let r := primeProduct q u
  have hr := primeProduct_pos hq u
  have hβ := positiveRoot_pow hr hd
  constructor
  · rintro ⟨x,hx⟩
    have hxC : (x : ℂ)^d = (r : ℂ) := by
      exact congrArg (algebraMap F ℂ) hx
    have hdiv : ((x:ℂ)/positiveRoot r d)^d = 1 := by
      rw [div_pow, hxC, hβ, div_self (by exact_mod_cast hr.ne')]
    obtain ⟨i,hi,he⟩ := hζ.eq_pow_of_pow_eq_one hdiv
    have hζn : ζ^i ≠ 0 := pow_ne_zero _ (hζ.ne_zero hd)
    have hxβ : positiveRoot r d = (x:ℂ)/(ζ^i) := by
      apply (eq_div_iff hζn).mpr
      rw [he, mul_div_cancel₀ _ (positiveRoot_ne_zero hr d)]
    rw [hxβ]
    exact div_mem x.property (pow_mem hζF _)
  · intro hm
    refine ⟨⟨positiveRoot r d, hm⟩, ?_⟩
    apply Subtype.ext
    exact hβ

/-- An Mth primitive root supplies the dth primitive root for every divisor d. -/
lemma primitive_divisor (F : IntermediateField ℚ ℂ) {M d : ℕ} (hM : M ≠ 0)
    (hdM : d ∣ M) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ M) (hζF : ζ ∈ F) :
    ∃ η : ℂ, IsPrimitiveRoot η d ∧ η ∈ F := by
  obtain ⟨t,ht⟩ := hdM
  refine ⟨ζ^t, ?_, pow_mem hζF _⟩
  exact hζ.pow (Nat.pos_of_ne_zero hM) (by rwa [mul_comm] at ht)

end Erd980
