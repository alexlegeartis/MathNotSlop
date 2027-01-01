import Mathlib.Data.Real.Basic
import Mathlib.Tactic
open Finset
lemma prodQuadError (f : ℕ → ℝ) (s : Finset ℕ)
    (hf : ∀ i ∈ s, f i ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ (∏ i ∈ s, (1-f i)) - (1 - ∑ i ∈ s, f i) ∧
    (∏ i ∈ s, (1-f i)) - (1 - ∑ i ∈ s, f i) ≤ (∑ i ∈ s, f i)^2 / 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h := hf a (mem_insert_self _ _)
    have ht : ∀ i ∈ s, f i ∈ Set.Icc (0:ℝ) 1 := fun i hi => hf i (mem_insert_of_mem hi)
    obtain ⟨hl,hu⟩ := ih ht
    have hs : 0 ≤ ∑ i ∈ s, f i := sum_nonneg fun i hi => (ht i hi).1
    rw [prod_insert ha, sum_insert ha]
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr h.2) hl,mul_nonneg h.1 hs]
    · nlinarith [mul_nonneg h.1 hl, sq_nonneg (f a)]
