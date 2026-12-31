import Mathlib.Tactic.Push
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
namespace MeanAux
def near {X : Type*} (f g : X → ℝ) (a b s : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ x, a - ε < s*f x ∧ b - ε < s*g x

theorem signs {X : Type*} (f g : X → ℝ) (a b : ℝ)
    (hf : ∀ x, |f x| ≤ a) (hg : ∀ x, |g x| ≤ b)
    (h : ∀ ε : ℝ, 0 < ε → ∃ x, a+b-ε < |f x + g x|) :
    near f g a b 1 ∨ near f g a b (-1) := by
  unfold near
  by_contra! hn
  obtain ⟨⟨e,he,hp⟩,d,hd,hm⟩ := hn
  obtain ⟨x,hx⟩ := h (min e d) (lt_min he hd)
  have he' := min_le_left e d
  have hd' := min_le_right e d
  obtain ⟨fl,fu⟩ := abs_le.mp (hf x)
  obtain ⟨gl,gu⟩ := abs_le.mp (hg x)
  by_cases hs : 0 ≤ f x + g x
  · rw [abs_of_nonneg hs] at hx
    exact (show b-e < 1*g x by linarith).not_ge (hp x (by linarith))
  · rw [abs_of_neg (lt_of_not_ge hs)] at hx
    exact (show b-d < -1*g x by linarith).not_ge (hm x (by linarith))
end MeanAux
