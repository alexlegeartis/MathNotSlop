import Mathlib.Analysis.Calculus.ContDiff.RCLike
open Filter Topology
lemma nearOne {f : ℝ → ℝ} (hf : ContDiffAt ℝ 1 f 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ s ∈ 𝓝 (1:ℝ), ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ C * |x-y| := by
  obtain ⟨K,s,hs,h⟩ := hf.exists_lipschitzOnWith
  refine ⟨K,K.coe_nonneg,s,hs,?_⟩
  intro x hx y hy
  simpa only [Real.dist_eq] using h.dist_le_mul x hx y hy
