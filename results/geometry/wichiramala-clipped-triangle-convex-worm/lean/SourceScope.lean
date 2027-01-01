import Final
import Support
noncomputable section
open Set
open scoped ENNReal
namespace Wichiramala

-- The full source class allows arcs of length at most one,
-- including the simple closed case with endpoints identified.
def SourceConvexUnitArc (s : Set Plane) : Prop :=
  ∃ γ : ℝ → Plane, ContinuousOn γ (Icc 0 1) ∧
    (∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1,
      γ t = γ u → t = u ∨ (t = 0 ∧ u = 1) ∨ (t = 1 ∧ u = 0)) ∧
    eVariationOn γ (Icc 0 1) ≤ 1 ∧
    s = γ '' Icc 0 1 ∧ s ⊆ frontier (convexHull ℝ s)

lemma unit_implies_source {s : Set Plane} (hs : UnitConvexArc s) :
    SourceConvexUnitArc s := by
  obtain ⟨γ,hc,hi,hl,hr,hf⟩ := hs
  refine ⟨γ,hc,?_,hl.le,hr,hf⟩
  intro t ht u hu he
  exact Or.inl (hi ht hu he)

theorem planeArc_source_class : SourceConvexUnitArc PlaneArc :=
  unit_implies_source planeArc_unit_convex

theorem not_cover_source : ¬ ∀ s : Set Plane, SourceConvexUnitArc s →
    ∃ f : Plane → Plane, Isometry f ∧ f '' s ⊆ PlaneQ := by
  intro h
  obtain ⟨f,hf,hsub⟩ := h PlaneArc planeArc_source_class
  exact no_euclidean_placement f hf hsub

end Wichiramala
