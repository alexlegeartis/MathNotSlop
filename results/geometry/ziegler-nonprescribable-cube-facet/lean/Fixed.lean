import Core
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
namespace CubeFix
abbrev Bits := Fin 3 → Bool
def corner (b : Bits) (i : Fin 3) : ℝ := if b i then 1 else -1
def val (c : ℝ) (d : Fin 3 → ℝ) (b : Bits) := c + ∑ i, d i * corner b i
lemma fixed {c : ℝ} {d : Fin 3 → ℝ} (pos : ∀ b, 0 ≤ val c d b)
    {x y : Bits} (hx : val c d x = 0) (hy : val c d y = 0)
    (i : Fin 3) (hi : d i ≠ 0) : x i = y i := by
  have cmp (a b : Bits) (ha : val c d a = 0) :
      d i * corner a i ≤ d i * corner b i := by
    have H := pos (Function.update a i (b i))
    unfold val at H ha
    rw [Fin.sum_univ_three] at H ha
    fin_cases i <;> simp [corner,Function.update_apply] at H ha ⊢ <;> linarith
  have he := mul_left_cancel₀ hi (le_antisymm (cmp x y hx) (cmp y x hy))
  cases h : x i <;> cases k : y i
  all_goals try norm_num [corner,h,k] at he
  all_goals norm_num [h,k]
lemma small (S : Finset Bits) {i j : Fin 3} (hne : i ≠ j)
    (hf : ∀ x ∈ S, ∀ y ∈ S, x i = y i ∧ x j = y j) : S.card ≤ 2 := by
  obtain ⟨k,hk⟩ : ∃ k : Fin 3, ∀ t : Fin 3, t=i ∨ t=j ∨ t=k := by
    fin_cases i <;> fin_cases j <;> first | exact (hne rfl).elim | decide
  have inj : Function.Injective (fun x : ↥S => x.val k) := by
    intro x y he
    apply Subtype.ext
    funext t
    obtain ⟨h1,h2⟩ := hf x x.property y y.property
    rcases hk t with rfl|rfl|rfl
    · exact h1
    · exact h2
    · exact he
  simpa using Fintype.card_le_of_injective _ inj
end CubeFix
