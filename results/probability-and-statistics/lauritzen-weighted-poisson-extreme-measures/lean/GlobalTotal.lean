import FiniteLaw

noncomputable section
open Filter MeasureTheory Set Finset
open scoped ENNReal Topology
namespace Lauritzen

-- Exact representation of equality of the countable nonnegative weighted
-- sum to y: all partial sums are bounded by y and one attains y. Because
-- these are integer sums, this is equivalent to their extended sum = y.
lemma totalExact_iff (ω:Omega) (y:ℕ) : ω∈totalExact y ↔
    (∀ n:ℕ,total n ω≤y) ∧ ∃ n:ℕ,total n ω=y := by
  simp only [totalExact,mem_iInter,totalEvent,mem_setOf_eq]
  constructor
  · intro H
    exact ⟨fun n=> (total_mono ω (show n≤y+1+n by omega)).trans_eq (H n),⟨y+1,by simpa using H 0⟩⟩
  · rintro ⟨H,⟨n,hn⟩⟩ j
    have H' : total (max n (y+1+j)) ω=y:=le_antisymm (H _) (hn ▸ total_mono ω (le_max_left _ _))
    exact totalEvent_nested (show y≤y+1+j by omega) (le_max_right _ _) H'
end Lauritzen
