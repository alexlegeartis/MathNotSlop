import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Basic
open Filter Topology
namespace OptimalCounts

/-- Only use positive budgets; no assertion about attainment at budget zero. -/
lemma escape {err : ℕ → ℝ} {count : ℕ → ℕ}
    (hpos : ∀ k : ℕ, 0 < k → 0 < err k)
    (hlim : Tendsto err atTop (𝓝 0))
    (hbest : ∀ n k : ℕ, 0 < n → 0 < k → count n ≤ k → err k ≤ err n) :
    Tendsto count atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop (1:ℕ), hlim.eventually (gt_mem_nhds (hpos (k+1) (Nat.succ_pos _)))] with n hn h
  change err n < err (k+1) at h
  exact le_of_not_gt fun hlt => h.not_ge (hbest n (k+1) hn (Nat.succ_pos _) (hlt.le.trans (Nat.le_succ k)))

lemma one_target {X I : Type*} [TopologicalSpace X] [T2Space X]
    (x : ℕ → X) (e : I → X) (he : Function.Injective e) :
    Set.Subsingleton {i | Tendsto x atTop (𝓝 (e i))} := by
  intro i hi j hj
  exact he (tendsto_nhds_unique hi hj)

lemma incompatible {X I : Type*} [TopologicalSpace X] [T2Space X]
    (x : ℕ → X) (e : I → X) {i j : I} (hne : e i ≠ e j) :
    ¬ Tendsto x atTop (𝓝 (e i)) ∨ ¬ Tendsto x atTop (𝓝 (e j)) := by
  by_cases h : Tendsto x atTop (𝓝 (e i))
  · exact Or.inr fun hj => hne (tendsto_nhds_unique h hj)
  · exact Or.inl h
end OptimalCounts
