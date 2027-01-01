import Base
namespace Poz
variable {A : Type*}
def weight : List (Option A) → ℕ
 | [] => 0
 | none::xs => weight xs
 | some _::xs => weight xs + 1

lemma strict_weight {w t : List (Option A)}
    (hl : w.length = t.length) (h : Fits w t) :
    w = t ∨ weight t < weight w := by
  induction w generalizing t with
  | nil => cases t <;> simp_all
  | cons x xs ih =>
    cases t with
    | nil => simp at hl
    | cons y ys =>
      have he := Nat.succ.inj hl
      have ht : Fits xs ys := by
        refine ⟨he.le, fun i hi a ha => ?_⟩
        exact h.2 (i+1) (Nat.succ_lt_succ hi) a ha
      have hx : ∀ a, y = some a → x = some a := by
        intro a ha
        exact Option.some.inj (h.2 0 (Nat.succ_pos _) a (congrArg some ha))
      rcases ih he ht with e|e
      · subst ys
        cases y with
        | none => cases x <;> simp [weight]
        | some a => rw [hx a rfl]; exact Or.inl rfl
      · right
        cases y with
        | none => cases x <;> simp only [weight] <;> omega
        | some a => rw [hx a rfl]; simp only [weight]; omega
end Poz
