import Mathlib.GroupTheory.FreeGroup.Reduce
open FreeGroup
namespace Katona
variable {α : Type*} [DecidableEq α]
def parentWord (g : FreeGroup α) := FreeGroup.mk g.toWord.tail
lemma parent_step (s : α × Bool) (g : FreeGroup α) :
    parentWord (FreeGroup.mk [s] * g) = g ∨ parentWord g = FreeGroup.mk [s] * g := by
  have h : (FreeGroup.mk [s] * g).toWord = FreeGroup.reduce (s :: g.toWord) := by
    rw [toWord_mul,toWord_mk]
    simp
  unfold parentWord
  rw [h, FreeGroup.reduce.cons,reduce_toWord]
  cases e : g.toWord with
  | nil =>
    left
    exact (congrArg FreeGroup.mk e).symm.trans mk_toWord
  | cons a as =>
    by_cases H : s.1 = a.1 ∧ s.2 = !a.2
    · right
      have hh := h
      rw [FreeGroup.reduce.cons,reduce_toWord,e] at hh
      simp [H] at hh
      exact (congrArg FreeGroup.mk hh).symm.trans mk_toWord
    · left
      simp only [if_neg H, List.tail_cons]
      exact (congrArg FreeGroup.mk e).symm.trans mk_toWord
end Katona
