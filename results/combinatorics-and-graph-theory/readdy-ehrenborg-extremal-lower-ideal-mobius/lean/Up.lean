import CubeBasics
open Finset
namespace Readdy
lemma make_star {r n : ℕ} (f : String r n) (i : Fin n)
    (hi : f i ≠ Symbol.star) :
    f ≤ Function.update f i Symbol.star ∧
    starCount (Function.update f i Symbol.star) = starCount f + 1 := by
  constructor
  · intro j
    by_cases h : j = i
    · subst j; exact symbol_le_iff.mpr (Or.inr (by simp))
    exact le_of_eq (Function.update_of_ne h _ _).symm
  · have he : stars (Function.update f i Symbol.star) = insert i (stars f) := by
      ext j
      by_cases h : j = i
      · subst j; simp
      simp [Function.update_of_ne h,h]
    unfold starCount
    rw [he,card_insert_of_notMem (by simpa using hi)]
lemma up_inj {r n : ℕ} (f : String r n) :
    Set.InjOn (fun i => Function.update f i Symbol.star) {i | f i ≠ Symbol.star} := by
  intro i hi j _ he
  by_contra h
  have hx := congrFun he i
  change Function.update f i Symbol.star i = Function.update f j Symbol.star i at hx
  rw [Function.update_self,Function.update_of_ne h] at hx
  exact hi hx.symm
end Readdy
