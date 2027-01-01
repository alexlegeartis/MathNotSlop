import Cells
import Mathlib.Analysis.Convex.Hull
namespace Hoehner
open Set
open scoped InnerProductSpace RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {N : ℕ} [NeZero N]

/-- The actual convex hull of a finite tuple has exactly the support function
used in the objective, including lower-dimensional polytopes. -/
lemma hull_support (a : Fin N→E) (u:E) :
    sSup ((fun x:E => ⟪x,u⟫_ℝ) '' convexHull ℝ (range a)) = score a u := by
  let S : Set E := {x | ⟪x,u⟫_ℝ≤score a u}
  have hs : Convex ℝ S := by
    intro x hx y hy p q hp hq hpq
    change ⟪p • x+q • y,u⟫_ℝ≤score a u
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
    change ⟪x,u⟫_ℝ≤score a u at hx
    change ⟪y,u⟫_ℝ≤score a u at hy
    calc
      _ ≤ p * score a u + q * score a u := add_le_add (mul_le_mul_of_nonneg_left hx hp) (mul_le_mul_of_nonneg_left hy hq)
      _ = _ := by rw [← add_mul,hpq,one_mul]
  have hin : range a⊆S := by rintro x ⟨i,rfl⟩; exact score_ge a u i
  have hh := convexHull_min hin hs
  obtain ⟨i,hi⟩ := score_attains a u
  exact IsGreatest.csSup_eq ⟨⟨a i,subset_convexHull ℝ _ (mem_range_self i),hi⟩,by
    rintro z ⟨x,hx,rfl⟩; exact hh hx⟩

lemma feasible_hull (K : Body E) (a : Fin N→E) :
    a ∈ feasible K N ↔ convexHull ℝ (range a) ⊆ K.carrier := by
  constructor
  · intro h
    apply convexHull_min _ K.convex
    rintro x ⟨i,rfl⟩
    exact h i
  · intro h i
    exact h (subset_convexHull ℝ _ (mem_range_self i))
end
end Hoehner
