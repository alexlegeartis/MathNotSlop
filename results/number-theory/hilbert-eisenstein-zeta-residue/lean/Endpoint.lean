import Criterion

namespace EisensteinCongruence

open Filter

variable {F G ι : Type*} [Field F]

structure CyclotomicInputs (V : Valuation F) (N : G → F) (Z : ℕ → F)
    (ρ logu : F) (b : ℤ) (D : ℕ) (vp : ℕ → ℤ) where
  wild : G
  tame_unit : ∀ k, ¬ D ∣ k → ∃ g, V.val (1-N g^k)=0
  wild_valuation : ∀ k, 0 < k → D ∣ k → V.val (1-N wild^k) = ((b+vp k:ℤ):WithTop ℤ)
  log_valuation : V.val logu = (b:WithTop ℤ)
  scalar : ∀ e : ℤ, ∃ c : F, V.val c = ((-e:ℤ):WithTop ℤ)
  weights : ℕ → ℕ
  weights_even_positive : ∀ n, 0 < weights n ∧ Even (weights n)
  norm_difference : ∀ k, 0 < k → Even k → D ∣ k →
    ∀ᶠ n in atTop, ∀ x, ((b+vp k:ℤ):WithTop ℤ) ≤
      V.val (N x^(k-1)-N x^(weights n-1))
  residue_interpolation : ∀ C : ℤ, ∀ᶠ n in atTop,
    (C:WithTop ℤ) ≤ V.val (((1-N wild^(weights n))*Z (weights n))-ρ*logu)

structure CoefficientInputs (V : Valuation F) (Z : ℕ → F)
    (raw normalized : ℕ → ι → F) (const : ℕ → F) where
  first : ι
  constant_unit : ∀ k, V.val (const k) = V.val (Z k)
  const_nonzero : ∀ k, 0 < k → Even k → const k ≠ 0
  raw_first : ∀ k, 0 < k → Even k → raw k first = 1
  raw_integral : ∀ k, 0 < k → Even k → ∀ i, 0 ≤ V.val (raw k i)
  normalized_mul : ∀ k, 0 < k → Even k → ∀ i, const k*normalized k i=raw k i

/-- All indices here are nonconstant coefficients at the principal cusp. -/
theorem hilbert_eisenstein_criterion (V : Valuation F) {N : G → F} {Z : ℕ → F}
    {ρ logu : F} {b : ℤ} {D : ℕ} {vp : ℕ → ℤ}
    {raw normalized : ℕ → ι → F} {const : ℕ → F}
    (DR : DRCongruences V N Z)
    (CI : CyclotomicInputs V N Z ρ logu b D vp)
    (C : CoefficientInputs V Z raw normalized const)
    {k : ℕ} {m : ℤ} (hk : 0 < k) (ek : Even k) (hm : 0 < m) :
    (∀ i, (m:WithTop ℤ) ≤ V.val (normalized k i)) ↔
      D ∣ k ∧ V.val ρ + (m : WithTop ℤ) ≤ (vp k : WithTop ℤ) := by
  rw [normalized_coeff_cutoff V (C.const_nonzero k hk ek) C.first
    (C.raw_first k hk ek) (C.raw_integral k hk ek) (C.normalized_mul k hk ek)]
  rw [C.constant_unit k]
  by_cases h : D ∣ k
  · obtain ⟨c,hc⟩ := CI.scalar (b+vp k)
    have H := inside_tame_close V DR CI.wild c ρ logu hc hk ek CI.weights
      CI.weights_even_positive (CI.norm_difference k hk ek h) CI.residue_interpolation
    rw [and_iff_right h]
    exact residue_cutoff V hm CI.log_valuation (CI.wild_valuation k hk h) H
  · have H := outside_tame_integral V DR hk ek (CI.tame_unit k h)
    constructor
    · intro hi
      have hh := H.trans hi
      rw [← WithTop.coe_zero,WithTop.coe_le_coe] at hh
      exact False.elim (by linarith)
    · exact fun E => False.elim (h E.1)

theorem no_congruence_of_zero_residue (V : Valuation F) {N : G → F} {Z : ℕ → F}
    {ρ logu : F} {b : ℤ} {D : ℕ} {vp : ℕ → ℤ}
    {raw normalized : ℕ → ι → F} {const : ℕ → F}
    (DR : DRCongruences V N Z)
    (CI : CyclotomicInputs V N Z ρ logu b D vp)
    (C : CoefficientInputs V Z raw normalized const)
    {k : ℕ} {m : ℤ} (hk : 0 < k) (ek : Even k) (hm : 0 < m) (zero : ρ=0) :
    ¬ (∀ i, (m:WithTop ℤ) ≤ V.val (normalized k i)) := by
  rw [hilbert_eisenstein_criterion V DR CI C hk ek hm,zero,V.zero]
  simp

#print axioms hilbert_eisenstein_criterion
#print axioms no_congruence_of_zero_residue
end EisensteinCongruence
