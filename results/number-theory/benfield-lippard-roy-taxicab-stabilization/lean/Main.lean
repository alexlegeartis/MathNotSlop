import Literal
namespace Taxicab

-- The zero excess has exactly the empty partition.
theorem empty_partition {k : ℕ} (hk : 0 < k) : P k 0 = 1 := by
  have he : parts k 0 = {0} := by
    ext s
    constructor
    · intro hs
      have h := part_card_bound hk hs
      simp only [Nat.zero_div, Nat.le_zero] at h
      simpa using Multiset.card_eq_zero.mp h
    · intro hs
      rw [Set.mem_singleton_iff.mp hs]
      simp [parts, excess]
  rw [P,he,Set.ncard_singleton]

-- Literal positive-power multiset counts.
def literalValues (k j m : ℕ) : Set ℕ :=
  {L | 0<L ∧ (summandMultisets k j L).ncard = m}

theorem literal_values_eq (k j m : ℕ) (hk : 0 < k) :
    literalValues k j m = exactValues k j m := by
  ext L
  simp only [literalValues, exactValues, Set.mem_ofPred_eq, literal_repr_count hk]

noncomputable def literalMinimum (k j m : ℕ) : Option ℕ := by
  classical
  exact if h : ∃ L, L ∈ literalValues k j m then some (Nat.find h) else none

theorem literal_minimum_eq (k j m : ℕ) (hk : 0 < k) :
    literalMinimum k j m = minimum k j m := by
  classical
  unfold literalMinimum minimum
  rw [literal_values_eq k j m hk]

-- Full statement of the published theorem, with exact weighted-part offsets.
theorem full_stabilization (waring : PositiveWaring) (k m : ℕ)
    (hk : 2 ≤ k) (hm : 2 ≤ m) :
    {E | (weightParts k E).ncard = m}.Finite ∧
    ∃ J : ℕ, 1 ≤ J ∧ ∀ j, J ≤ j →
      literalValues k j m = (fun E => j+E) '' {E | (weightParts k E).ncard = m} := by
  obtain ⟨hf,J,hJ,heq⟩ := literal_stabilization waring k m hk hm
  exact ⟨hf,J,hJ,fun j hj => (literal_values_eq k j m (by omega)).trans (heq j hj)⟩

-- The two alternatives in BLR Conjecture 1.6 (v1), 1.7 (journal).
theorem benfield_lippard_roy (waring : PositiveWaring) :
    ∀ k m : ℕ, 2 ≤ k → 2 ≤ m → ∃ J : ℕ, 1 ≤ J ∧
      ((∀ j ≥ J, ∃ L : ℕ, literalMinimum k j m = some L ∧
        literalMinimum k (j+1) m = some (L+1)) ∨
       (∀ j ≥ J, literalMinimum k j m = none)) := by
  intro k m hk hm
  have h := conjecture_1_6 waring k m hk hm
  have hk' : 0 < k := by omega
  simpa only [literal_minimum_eq k _ m hk'] using h

end Taxicab

#print Taxicab.PositiveWaring
#print Taxicab.reprs
#print Taxicab.summandMultisets
#print Taxicab.weightParts
#print Taxicab.literalMinimum
#print axioms Taxicab.literal_bijection_count
#print axioms Taxicab.empty_partition
#print axioms Taxicab.full_stabilization
#print axioms Taxicab.eventual_minimum
#print axioms Taxicab.benfield_lippard_roy
