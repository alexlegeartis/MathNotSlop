import PosNull
import Cutoff
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace SP
noncomputable section
lemma cutoff_positive (hS : SpacingInput) {w : ℕ→ℕ→ℝ} {α : ℝ} {c : ℕ→ℝ} {m : ℝ}
    (hc : CutValid w α c) (ha : 0 < α) (hs : α < 1) (hm : 0 < m)
    (hw : ∀ n j, 1 < j → j < n → m ≤ w n j) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop, a ≤ c n := by
  obtain ⟨a,ha',N,hN⟩ := B_positive_tail hm hs hw
  refine ⟨a,ha',?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 3] with n hn hn3
  exact cutoff_lower hS hc ha hn3 (hN n hn)
end
end SP
