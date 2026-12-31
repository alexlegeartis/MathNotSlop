import Discrete
open scoped ENNReal
namespace Janson
theorem tv_good_record {α : Type*} (p q : DLaw α) (G : Set α) (η : ℝ≥0∞)
    (h : ∀ x ∈ G, p x ≤ q x + η * p x) : TVClose p q (η + p.prob Gᶜ) := by
  classical
  have one (A : Set α) : p.prob A ≤ q.prob A + (η + p.prob Gᶜ) := by
    have e : η = ∑' x, η * p x := by
      rw [ENNReal.tsum_mul_left]
      change η = η * (∑' x, p.mass x)
      rw [p.total,mul_one]
    unfold DLaw.prob
    rw [e, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
    apply ENNReal.tsum_le_tsum
    intro x
    by_cases ha : x ∈ A
    · by_cases hg : x ∈ G
      · simpa [ha,hg] using h x hg
      · simp [ha,hg,add_assoc]; exact le_trans le_add_self le_add_self
    · simp [ha]
  intro A
  refine ⟨one A, ?_⟩
  apply (ENNReal.add_le_add_iff_left (prob_ne_top p Aᶜ)).mp
  calc
    _ ≤ (q.prob Aᶜ + (η + p.prob Gᶜ)) + q.prob A := add_le_add_left (one Aᶜ) _
    _ = p.prob Aᶜ + (p.prob A + (η + p.prob Gᶜ)) := by
      rw [show q.prob Aᶜ + (η + p.prob Gᶜ) + q.prob A =
          q.prob A + q.prob Aᶜ + (η + p.prob Gᶜ) by ac_rfl, prob_compl q A,
          ← prob_compl p A]
      ac_rfl
end Janson
