import CubeBasics
open Finset
noncomputable section
namespace Readdy
variable {r n : ℕ}
def lowerAt (g : String r n) (p : (↥(stars g)) × Fin r) : String r n :=
  Function.update g p.1.val (Symbol.color p.2)
lemma lowerAt_ok (g : String r n) (p : (↥(stars g)) × Fin r) :
    lowerAt g p ≤ g ∧ starCount (lowerAt g p) + 1 = starCount g := by
  rcases p with ⟨⟨i,hi⟩,c⟩
  have hs := (mem_stars g i).mp hi
  change Function.update g i (Symbol.color c) ≤ g ∧
    starCount (Function.update g i (Symbol.color c)) + 1 = starCount g
  constructor
  · intro j
    by_cases h : j = i
    · subst j; exact symbol_le_iff.mpr (Or.inr hs)
    exact le_of_eq (Function.update_of_ne h _ _)
  · have h : stars (Function.update g i (Symbol.color c)) = (stars g).erase i := by
      ext j
      by_cases hj : j = i
      · subst j; simp
      simp [Function.update_of_ne hj,hj]
    unfold starCount
    rw [h,card_erase_add_one hi]
lemma lowerAt_inj (g : String r n) : Function.Injective (lowerAt g) := by
  rintro ⟨⟨i,hi⟩,c⟩ ⟨⟨j,hj⟩,d⟩ h
  have hx := congrFun h i
  change Function.update g i (Symbol.color c) i = Function.update g j (Symbol.color d) i at hx
  by_cases he : i = j
  · subst j; simp only [Function.update_self,Symbol.color.injEq] at hx
    subst d; rfl
  · rw [Function.update_self,Function.update_of_ne he,(mem_stars g i).mp hi] at hx
    contradiction
end Readdy
