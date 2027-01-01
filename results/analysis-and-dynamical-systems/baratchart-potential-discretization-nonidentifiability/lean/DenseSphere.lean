import Base
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Order.IntermediateValue
open Set Metric
namespace Baratchart
lemma dense_without_finite {X : Type*} [MetricSpace X] {K F : Set X} (h : IsPreconnected K)
    (hf : F.Finite) {x y : X} (hx : x ∈ K) (hy : y ∈ K) (hn : x ≠ y) :
    x ∈ closure (K \ F) := by
  apply Metric.mem_closure_iff.mpr
  intro ε he
  let f := fun z => dist x z
  have hp : 0 < min ε (f y) := lt_min he (dist_pos.mpr hn)
  have ex : ¬ Ioo 0 (min ε (f y)) ⊆ f '' F :=
    fun sub => (Set.Ioo_infinite hp) ((hf.image f).subset sub)
  obtain ⟨r,hr,hnot⟩ := Set.not_subset.mp ex
  have hc : Continuous f := continuous_const.dist continuous_id
  have hit : r ∈ Icc (f x) (f y) :=
    ⟨by simpa [f] using hr.1.le, (lt_min_iff.mp hr.2).2.le⟩
  obtain ⟨z,hz,hzr⟩ := h.intermediate_value hx hy hc.continuousOn hit
  exact ⟨z,⟨hz,fun hm => hnot ⟨z,hm,hzr⟩⟩,hzr.trans_lt (lt_min_iff.mp hr.2).1⟩

lemma dense_sphere {n : ℕ} (hn : 2 ≤ n) {F : Set (E n)} (hf : F.Finite) :
    S n 1 ⊆ closure (S n 1 \ F) := by
  have hd : 1 < Module.rank ℝ (E n) :=
    Module.one_lt_rank_of_one_lt_finrank (by simpa [E] using (show 1 < n from hn))
  intro x hx
  have he : ‖x‖ = 1 := by simpa [S, Metric.mem_sphere] using hx
  have hy : -x ∈ S n 1 := by simp [S, Metric.mem_sphere,he]
  have hne : x ≠ -x := by
    intro e
    have hh : (2:ℝ) • x = 0 := by rw [two_smul, ← neg_eq_iff_add_eq_zero]; exact e.symm
    have hz := (smul_eq_zero.mp hh).resolve_left (by norm_num)
    simp [hz] at he
  exact dense_without_finite (isPreconnected_sphere hd 0 1) hf hx hy hne
end Baratchart
