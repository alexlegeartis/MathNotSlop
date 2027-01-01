import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
open Set
theorem positive_endpoint_bounds (w : ℝ → ℝ) (hc : ContinuousOn w (Icc 0 1))
    (hz : 0 < w 0) (hp : ∀ u ∈ Ioc (0 : ℝ) 1, 0 < w u) :
    ∃ m M : ℝ, 0 < m ∧ ∀ u ∈ Icc (0 : ℝ) 1, m ≤ w u ∧ w u ≤ M := by
  have hn : (Icc (0 : ℝ) 1).Nonempty := ⟨0, le_rfl, zero_le_one⟩
  obtain ⟨a, ha, hmin⟩ := isCompact_Icc.exists_isMinOn hn hc
  obtain ⟨b, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hn hc
  refine ⟨w a, w b, ?_, fun u hu => ⟨hmin hu,hmax hu⟩⟩
  rcases ha.1.eq_or_lt with e | h
  · exact e ▸ hz
  · exact hp a ⟨h,ha.2⟩
