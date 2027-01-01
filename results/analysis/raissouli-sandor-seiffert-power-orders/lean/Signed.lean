import PairMeans
namespace Seiffert
lemma signed_ratio_eq (f : ℝ → ℝ) (hf : ∀ t, f (-t) = -f t) (x y : ℝ) :
    |x-y| / (2 * f (ratio x y)) = (x-y) / (2 * f ((x-y)/(x+y))) := by
  unfold ratio
  rcases le_total 0 (x-y) with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, show -(x-y)/(x+y)= -((x-y)/(x+y)) by ring, hf, mul_neg, neg_div_neg_eq]
lemma signed_formulas (x y : ℝ) :
    pairT x y = (x-y)/(2*Real.arctan ((x-y)/(x+y))) ∧
    pairP x y = (x-y)/(2*Real.arcsin ((x-y)/(x+y))) ∧
    pairNS x y = (x-y)/(2*asinh ((x-y)/(x+y))) :=
  ⟨signed_ratio_eq _ (fun t => Real.arctan_neg t) x y,
   signed_ratio_eq _ (fun t => Real.arcsin_neg t) x y,
   signed_ratio_eq _ asinh_neg x y⟩
end Seiffert
