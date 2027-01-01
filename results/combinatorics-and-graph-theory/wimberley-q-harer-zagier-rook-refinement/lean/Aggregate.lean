import PolynomialResult
namespace WQ
open Finset Polynomial
noncomputable section
def allPlacements (r t s : ℕ) : Finset Board := by
  classical
  exact (boundedLists (s+t) r).filter (Good s (s+t))

lemma all_iff {r t s : ℕ} {p : Board} :
    p ∈ allPlacements r t s ↔ Good s (s+t) p ∧ p.length=r := by
  classical
  rw [allPlacements,mem_filter]
  constructor
  · intro h
    exact ⟨h.2,(boundedLists_iff.mp h.1).1⟩
  · rintro ⟨hg,hr⟩
    exact ⟨boundedLists_iff.mpr ⟨hr,good_bounds hg⟩,hg⟩

lemma all_partition (r t s : ℕ) :
    allPlacements r t s = (range (min r s+1)).biUnion (literal r t s) := by
  ext p
  rw [all_iff,mem_biUnion]
  constructor
  · rintro ⟨hg,hr⟩
    have H := count_split s p
    have ho := old_le hg
    refine ⟨oldCount s p,mem_range.mpr (by rw [Nat.lt_succ_iff]; exact le_min (by omega) ho),
      literal_iff.mpr ⟨hg,hr,rfl⟩⟩
  · rintro ⟨k,hk,hp⟩
    exact ⟨(literal_iff.mp hp).1,(literal_iff.mp hp).2.1⟩

def allPoly (r t s : ℕ) : Polynomial ℝ :=
    ∑ p ∈ allPlacements r t s, X^(uncancelled p + area p -(r+1).choose 2)
lemma all_poly (r t s : ℕ) :
    allPoly r t s = ∑ k ∈ range (min r s+1), Wpoly r t s k := by
  rw [allPoly,all_partition,sum_biUnion]
  · rfl
  · intro i hi j hj hne
    refine disjoint_left.mpr ?_
    intro p hp hq
    exact hne ((literal_iff.mp hp).2.2.symm.trans (literal_iff.mp hq).2.2)

lemma harer_zagier (n s : ℕ) :
    allPoly n n s = ∑ k ∈ range (min n s+1), squareTerm s n k := by
  rw [all_poly]
  exact sum_congr rfl fun k _ => square_polynomial s n k
end
end WQ
