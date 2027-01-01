import Mathlib.Data.Real.Basic
import Mathlib.Tactic
open Finset
noncomputable section
namespace ClockRound
def err (w c : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => err w c n + w n * ((if err w c n ≤ 0 then 1 else 0) - c n)
theorem greedy (w c : ℕ → ℝ) (hw : ∀ i, w i ∈ Set.Icc (0:ℝ) 1)
    (hc : ∀ i, c i ∈ Set.Icc (0:ℝ) 1) :
    ∃ u : ℕ → ℝ, (∀ i, u i = 0 ∨ u i = 1) ∧
      ∀ n, |(∑ i ∈ range n, w i * u i) - ∑ i ∈ range n, w i * c i| ≤ 1 := by
  let u := fun i => if err w c i ≤ 0 then (1:ℝ) else 0
  refine ⟨u,fun i => by unfold u; split <;> simp,?_⟩
  intro n
  have eqn : (∑ i ∈ range n, w i * u i) - (∑ i ∈ range n, w i * c i) = err w c n := by
    induction n with
    | zero => simp [err]
    | succ k ih =>
      rw [sum_range_succ,sum_range_succ,err]
      have hu : u k = (if err w c k ≤ 0 then (1:ℝ) else 0) := rfl
      rw [hu]; linarith
  rw [eqn,abs_le]
  clear eqn
  induction n with
  | zero => norm_num [err]
  | succ k ih =>
    have h := mul_nonneg (hw k).1 (hc k).1
    have j := mul_le_of_le_one_right (hw k).1 (hc k).2
    have l := (hw k).2
    rw [err]
    split <;> constructor <;> linarith [ih.1, ih.2]
end ClockRound
