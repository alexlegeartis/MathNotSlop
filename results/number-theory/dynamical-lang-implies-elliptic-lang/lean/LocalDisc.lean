import HeightModel
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Positivity

open scoped BigOperators
namespace DynamicalLang
open Height

def shortDisc {K : Type*} [Field K] (a b : K) := -16 * (4*a^3 + 27*b^2)
theorem shortDisc_scale {K : Type*} [Field K] (a b u : K) :
    shortDisc (scaled a b u).1 (scaled a b u).2 = u^12*shortDisc a b := by
  simp only [shortDisc,scaled]
  ring

theorem hOf_sum_le {K : Type*} [Field K] [AdmissibleAbsValues K]
    (c : ℝ) (hc : 0 ≤ c) (a b : K) :
    hOf c (a+b) ≤ hOf c a + hOf c b + c*(totalWeight K)*Real.log 2 := by
  have hh := mul_le_mul_of_nonneg_left (logHeight₁_add_le a b) hc
  dsimp [hOf]
  linarith only [hh]

theorem shortDisc_height {K : Type*} [Field K] [AdmissibleAbsValues K]
    (c : ℝ) (hc : 0 ≤ c) (a b : K) :
    hOf c (shortDisc a b) ≤
      hOf c (-16:K)+hOf c (4:K)+hOf c (27:K)+c*(totalWeight K)*Real.log 2 +
      3*hOf c a + 2*hOf c b := by
  have h0 := hOf_mul_le hc (-16:K) (4*a^3+27*b^2)
  have h1 := hOf_sum_le c hc (4*a^3) (27*b^2)
  have h2 := hOf_mul_le hc (4:K) (a^3)
  have h3 := hOf_mul_le hc (27:K) (b^2)
  rw [hOf_pow] at h2 h3
  norm_num at h2 h3
  simp only [shortDisc]
  linarith only [h0,h1,h2,h3]

theorem local_clearing (a b v : ℤ) :
    0 ≤ a + 4*(max 0 (max (-a) (-b))) ∧
    0 ≤ b + 6*(max 0 (max (-a) (-b))) ∧
    v+12*max 0 (max (-a) (-b)) ≤ max 0 v+12*(max 0 (-a))+12*(max 0 (-b)) := by
  have h0 : 0 ≤ max 0 (max (-a) (-b)) := le_max_left _ _
  have ha : -a ≤ max 0 (max (-a) (-b)) := (le_max_left _ _).trans (le_max_right _ _)
  have hb : -b ≤ max 0 (max (-a) (-b)) := (le_max_right _ _).trans (le_max_right _ _)
  have h1 : max 0 (max (-a) (-b)) ≤ max 0 (-a)+max 0 (-b) := by
    have := le_max_right (0:ℤ) (-a)
    have := le_max_right (0:ℤ) (-b)
    have := le_max_left (0:ℤ) (-a)
    have := le_max_left (0:ℤ) (-b)
    exact max_le (by omega) (max_le (by omega) (by omega))
  have hv := le_max_right (0:ℤ) v
  omega

theorem weighted_disc_bound {I : Type*} (primes : Finset I) (w : I → ℝ)
    (a b v d : I → ℤ) (A B Δ : ℝ)
    (hw : ∀ i ∈ primes, 0 ≤ w i)
    (loc : ∀ i ∈ primes, d i ≤ v i + 12 * max 0 (max (-a i) (-b i)))
    (hA : ∑ i ∈ primes, w i * (max 0 (-a i) : ℤ) ≤ A)
    (hB : ∑ i ∈ primes, w i * (max 0 (-b i) : ℤ) ≤ B)
    (hΔ : ∑ i ∈ primes, w i * (max 0 (v i) : ℤ) ≤ Δ) :
    ∑ i ∈ primes, w i * (d i : ℝ) ≤ Δ + 12*A + 12*B := by
  have hw' : ∀ i ∈ primes, w i * (d i : ℝ) ≤
        w i * (max 0 (v i) : ℤ) + 12*(w i * (max 0 (-a i) : ℤ)) +
          12*(w i * (max 0 (-b i) : ℤ)) := by
    intro i hi
    have h := (loc i hi).trans (local_clearing (a i) (b i) (v i)).2.2
    have H := mul_le_mul_of_nonneg_left (show (d i : ℝ) ≤ (↑(max 0 (v i)) : ℝ) +
      12*(↑(max 0 (-a i)) : ℝ) + 12*(↑(max 0 (-b i)) : ℝ) by exact_mod_cast h) (hw i hi)
    linarith only [H]
  have hs := Finset.sum_le_sum hw'
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hs
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hs
  linarith only [hs,hA,hB,hΔ]

#print axioms shortDisc_height
#print axioms weighted_disc_bound
end DynamicalLang
