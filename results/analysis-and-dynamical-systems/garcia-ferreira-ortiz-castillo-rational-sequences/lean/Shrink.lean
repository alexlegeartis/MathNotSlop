import Mathlib.Tactic.Linarith
import Mathlib.Topology.DerivedSet
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Compactness.Compact
open Set Filter Topology Metric
namespace RationalSeq
variable {X : Type*} [MetricSpace X]
lemma shrink (A : Set X) (K : ℕ → Set X) (b : X) (hb : b ∈ derivedSet A)
    (hk : ∀ d : ℝ, 0 < d → ∀ᶠ i in atTop, K i ⊆ ball b d) :
    derivedSet (A ∪ ⋃ i, K i) = derivedSet A ∪ ⋃ i, derivedSet (K i) := by
  let R := derivedSet A ∪ ⋃ i, derivedSet (K i)
  have hf (n : ℕ) : derivedSet (A ∪ ⋃ i < n, K i) ⊆ R := by
    induction n with
    | zero => simpa using (show derivedSet A ⊆ R from subset_union_left)
    | succ n ih =>
      have eq : (A ∪ ⋃ i < n+1, K i) = (A ∪ ⋃ i < n, K i) ∪ K n := by
        ext x
        simp only [mem_union,mem_iUnion,exists_prop]
        constructor
        · rintro (h|⟨i,hi,h⟩)
          · exact Or.inl (Or.inl h)
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with ht|rfl
          · exact Or.inl (Or.inr ⟨i,ht,h⟩)
          · exact Or.inr h
        · rintro ((h|⟨i,hi,h⟩)|h)
          · exact Or.inl h
          · exact Or.inr ⟨i,Nat.lt_succ_of_lt hi,h⟩
          · exact Or.inr ⟨n,Nat.lt_succ_self n,h⟩
      rw [eq,derivedSet_union]
      exact union_subset ih (fun x hx => Or.inr (mem_iUnion.mpr ⟨n,hx⟩))
  apply le_antisymm
  · intro x hx
    by_cases e : x = b
    · exact Or.inl (e.symm ▸ hb)
    have hd := dist_pos.mpr e
    obtain ⟨n,hn⟩ := eventually_atTop.1 (hk _ (half_pos hd))
    have hu := (mem_derivedSet.mp hx).nhds_inter (ball_mem_nhds x (half_pos hd))
    apply hf n
    refine derivedSet_mono _ _ ?_ (mem_derivedSet.mpr hu)
    rintro y ⟨hy,ha|hu'⟩
    · exact Or.inl ha
    obtain ⟨i,hi⟩ := mem_iUnion.mp hu'
    have lt : i < n := by
      by_contra! hh
      have lt1 := mem_ball.mp hy
      have lt2 := mem_ball.mp (hn i hh hi)
      rw [dist_comm y x] at lt1
      linarith [dist_triangle x y b]
    exact Or.inr (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨lt,hi⟩⟩)
  · refine union_subset (derivedSet_mono _ _ subset_union_left) (iUnion_subset fun i => ?_)
    exact derivedSet_mono _ _ ((subset_iUnion K i).trans subset_union_right)
lemma shrink_closed (A : Set X) (K : ℕ → Set X) (b : X) (hb : b ∈ derivedSet A)
    (hk : ∀ d : ℝ, 0 < d → ∀ᶠ i in atTop, K i ⊆ ball b d)
    (ha : IsClosed A) (hc : ∀ i, IsClosed (K i)) : IsClosed (A ∪ ⋃ i, K i) := by
  rw [isClosed_iff_derivedSet_subset,shrink A K b hb hk]
  exact union_subset_union ((isClosed_iff_derivedSet_subset _).mp ha)
    (iUnion_mono fun i => (isClosed_iff_derivedSet_subset _).mp (hc i))
end RationalSeq
