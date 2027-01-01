import Jump
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
open Submodule
open scoped RealInnerProductSpace
namespace Covariogram
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem sep_vector (P : Submodule ℝ V) (z : V) (hz : z ∉ P) :
    ∃ x ∈ Pᗮ, ⟪z,x⟫ ≠ 0 := by
  by_contra! h
  apply hz
  rw [← P.orthogonal_orthogonal]
  exact ((Pᗮ).mem_orthogonal' z).mpr h

theorem sep_from_order {n : ℕ} (v : Fin n → V) (hv : ∀ i, v i ≠ 0)
    (hs : ∀ i j k, i < k → j < k → v k ∉ span ℝ ({v i,v j} : Set V))
    (L : Fin n → V →L[ℝ] ℝ) (hl : ∀ i x, L i x = ⟪v i,x⟫) :
    PairSeparate L ∧ TripleSeparate L := by
  have one : ∀ i j, i ≠ j → v j ∉ span ℝ ({v i} : Set V) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · simpa using hs i i j h h
    · intro hm
      have hh : v j ∉ span ℝ (∅ : Set V) := by simpa using hv j
      have ha : v i ∉ span ℝ ({v j} : Set V) := by simpa using hs j j i h h
      apply ha
      have hm' : v j ∈ span ℝ (insert (v i) (∅ : Set V)) := by simpa using hm
      have hh' := mem_span_insert_exchange (K:=ℝ) (s:=(∅ : Set V)) (x:=v j) (y:=v i) hm' hh
      simpa using hh'
  refine ⟨⟨fun i => ⟨v i, by rw [hl]; exact (inner_self_ne_zero (𝕜:=ℝ)).mpr (hv i)⟩, ?_⟩, ?_⟩
  · intro i j hij
    obtain ⟨x,hx,hne⟩ := sep_vector _ _ (one i j hij)
    exact ⟨x, by rw [hl]; exact mem_orthogonal_singleton_iff_inner_right.mp hx, by rwa [hl]⟩
  · intro i j k hij hik hjk
    let P := span ℝ ({v i,v j} : Set V)
    have hk : v k ∉ P := by
      intro hm
      change v k ∈ span ℝ ({v i,v j} : Set V) at hm
      rcases lt_or_gt_of_ne hij with h | h
      · rcases lt_or_gt_of_ne hjk with h' | h'
        · exact hs i j k (h.trans h') h' hm
        · rw [Set.pair_comm] at hm
          exact hs k i j h' h (mem_span_insert_exchange (K:=ℝ) (s:={v i}) (x:=v k) (y:=v j) hm (one i k hik))
      · rcases lt_or_gt_of_ne hik with h' | h'
        · exact hs i j k h' (h.trans h') hm
        · exact hs k j i h' h (mem_span_insert_exchange (K:=ℝ) (s:={v j}) (x:=v k) (y:=v i) hm (one j k hjk))
    obtain ⟨x,hx,hne⟩ := sep_vector P _ hk
    have hh := (P.mem_orthogonal x).mp hx
    refine ⟨x, ?_, ?_, by rwa [hl]⟩
    · rw [hl]; exact hh _ (subset_span (by simp))
    · rw [hl]; exact hh _ (subset_span (by simp))
end Covariogram
