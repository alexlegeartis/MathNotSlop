import CenterLattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open MeasureTheory Set
open scoped ENNReal
namespace KoldobskySplit

noncomputable def latticeCount {d : ℕ} (K : Set (Fin d → ℝ)) : ℕ :=
  Nat.card {x : Fin d → ℤ // liftZ x ∈ K}

noncomputable def sectionCount {d : ℕ} (v : (Fin d → ℤ) →ₗ[ℤ] ℤ) (K : Set (Fin d → ℝ)) : ℕ :=
  Nat.card {x : Fin d → ℤ // liftZ x ∈ K ∧ v x = 0}

theorem sectionCount_eq_chart {n : ℕ} (v : (Fin (n+1) → ℤ) →ₗ[ℤ] ℤ)
    (z : Fin (n+1) → ℤ) (hz : v z = 1) (K : Set (Fin (n+1) → ℝ)) :
    sectionCount v K = latticeCount (fiber (productChart (squareChart n v z hz) '' K) 0) :=
  Nat.card_congr (centerLatticeEquiv v z hz K)

theorem large_width_count {n : ℕ} (u z : Fin (n+1) → ℤ) (hz : dotLin u z = 1)
    (K : Set (Fin (n+1) → ℝ)) (hK : MeasurableSet K) (w : ℝ)
    (hw : 0 ≤ w)
    (hslab : ∀ x ∈ K, dotLin (fun i => (u i : ℝ)) x ∈ Icc (-w/2) (w/2))
    (hV : volume K ≠ ⊤)
    (hW : volume (fiber (productChart (squareChart n (dotLin u) z hz) '' K) 0) ≠ ⊤)
    (hBrunn : ∀ t,
      volume (fiber (productChart (squareChart n (dotLin u) z hz) '' K) t) ≤
      volume (fiber (productChart (squareChart n (dotLin u) z hz) '' K) 0))
    (hFreyerLucasUpper : (latticeCount K : ℝ) ≤ (8/7 : ℝ) * (volume K).toReal)
    (hFreyerLucasLower :
      (3/4 : ℝ) * (volume (fiber (productChart (squareChart n (dotLin u) z hz) '' K) 0)).toReal ≤
        (latticeCount (fiber (productChart (squareChart n (dotLin u) z hz) '' K) 0) : ℝ)) :
    (latticeCount K : ℝ) ≤ (32/21 : ℝ) * w * (sectionCount (dotLin u) K : ℝ) := by
  let B := fiber (productChart (squareChart n (dotLin u) z hz) '' K) 0
  have hh : volume K ≤ volume B * ENNReal.ofReal w := by
    have H := chart_slab_bound u z hz K hK (-w/2) (w/2) hslab hBrunn
    have e : w/2 - (-w/2) = w := by ring
    rwa [e] at H
  have hhh : (volume K).toReal ≤ (volume B).toReal * w := by
    have h' := (ENNReal.toReal_le_toReal hV (ENNReal.mul_ne_top hW ENNReal.ofReal_ne_top)).2 hh
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hw] at h'
  rw [sectionCount_eq_chart _ z hz]
  calc
    (latticeCount K : ℝ) ≤ (8/7 : ℝ) * (volume K).toReal := hFreyerLucasUpper
    _ ≤ (8/7 : ℝ) * ((volume B).toReal * w) :=
      mul_le_mul_of_nonneg_left hhh (by norm_num)
    _ = (32/21 : ℝ) * w * ((3/4 : ℝ) * (volume B).toReal) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hFreyerLucasLower (by positivity)

def KoldobskyLinearUpper : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n →
    ∀ (K : Set (Fin n → ℝ)), IsCompact K → Convex ℝ K →
      (∀ x ∈ K, -x ∈ K) →
      Submodule.span ℝ (liftZ '' {x : Fin n → ℤ | liftZ x ∈ K}) = ⊤ →
      ∀ M : ℝ, 0 ≤ M → M^n = (volume K).toReal →
        ∃ u : Fin n → ℤ, u ≠ 0 ∧
          (latticeCount K : ℝ) ≤ C * n * M * (sectionCount (dotLin u) K : ℝ)

#print axioms large_width_count
end KoldobskySplit
