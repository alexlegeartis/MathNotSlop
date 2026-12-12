import RemoveAdditive
import Mathlib.Data.Finite.Prod

namespace DynamicalLang

/-- Only the image of the small-height points matters: ambient fields need not be fixed. -/
theorem finite_small_heights {ι F : Type*} (H : ι → ℝ)
    (read : F × F × F → ℝ) (S : Set F) (finite : S.Finite)
    (cert : ∀ i, H i ≤ 1 → ∃ a b x, a ∈ S ∧ b ∈ S ∧ x ∈ S ∧
        H i = read (a,b,x)) :
    Set.Finite {t : ℝ | ∃ i, t = H i ∧ H i ≤ 1} := by
  refine ((finite.prod (finite.prod finite)).image read).subset ?_
  rintro t ⟨i,rfl,hi⟩
  obtain ⟨a,b,x,ha,hb,hx,he⟩ := cert i hi
  exact ⟨(a,b,x),⟨ha,hb,hx⟩,he.symm⟩

#print axioms finite_small_heights
end DynamicalLang
