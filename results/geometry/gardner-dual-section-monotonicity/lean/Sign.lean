import Moments
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace GardnerSection

/-- A negative quadratic coefficient dominates an explicitly uniform cubic error. -/
theorem strict_near_zero (f : ℝ → ℝ) (a C δ : ℝ)
    (hδ : 0 < δ) (ha : a < 0) (hC : 0 ≤ C)
    (err : ∀ t, |t| < δ → |f t - a*t^2| ≤ C*|t|^3) :
    ∃ ε > 0, ∀ t, 0 < |t| → |t| < ε → f t < 0 := by
  let ε := min δ (-a/(2*(C+1)))
  have den : 0 < 2*(C+1) := by positivity
  have ep : 0 < ε := lt_min hδ (div_pos (neg_pos.mpr ha) den)
  refine ⟨ε,ep,fun t ht hte => ?_⟩
  have hx : |t| < δ := hte.trans_le (min_le_left _ _)
  have he := (abs_le.mp (err t hx)).2
  have htC := (lt_div_iff₀ den).mp (hte.trans_le (min_le_right _ _))
  have hs : C*|t| < -a/2 := by nlinarith only [htC,ht]
  have sqp : 0 < |t|^2 := pow_pos ht _
  have hh := mul_lt_mul_of_pos_right hs sqp
  have e := sq_abs t
  nlinarith only [he,hh,e,sqp,ha, mul_neg_of_neg_of_pos ha sqp]

theorem strict_from_separate_log_errors (M K : ℝ → ℝ) (a b C D δ : ℝ)
    (hδ : 0 < δ) (hab : b < a) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (pos : ∀ t, |t| < δ → 0 < M t ∧ 0 < K t)
    (errM : ∀ t, |t| < δ → |Real.log (M t) - a*t^2| ≤ C*|t|^3)
    (errK : ∀ t, |t| < δ → |Real.log (K t) - b*t^2| ≤ D*|t|^3) :
    ∃ ε > 0, ∀ t, 0 < |t| → |t| < ε → K t < M t := by
  let f := fun t => Real.log (K t) - Real.log (M t)
  have e : ∀ t, |t| < δ → |f t - (b-a)*t^2| ≤ (C+D)*|t|^3 := by
    intro t ht
    dsimp [f]
    rw [show Real.log (K t) - Real.log (M t) - (b-a)*t^2 =
        (Real.log (K t)-b*t^2) - (Real.log (M t)-a*t^2) by ring]
    have h := abs_sub (Real.log (K t)-b*t^2) (Real.log (M t)-a*t^2)
    linarith only [h,errK t ht,errM t ht]
  obtain ⟨η,hη,h⟩ := strict_near_zero f (b-a) (C+D) δ hδ (sub_neg.mpr hab) (by positivity) e
  refine ⟨min η δ,lt_min hη hδ,fun t ht hs => ?_⟩
  have hp := pos t (hs.trans_le (min_le_right _ _))
  have H := h t ht (hs.trans_le (min_le_left _ _))
  exact (Real.log_lt_log_iff hp.2 hp.1).mp (sub_neg.mp H)

#print axioms strict_from_separate_log_errors
end GardnerSection
