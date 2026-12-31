import FoldingTheorem
import TriangleBody
open Set MeasureTheory
namespace PrescribedRectangle
noncomputable section

-- Exact original unit-area conjecture, as stated after Lemma 3.5 in the 2026 VOR,
-- with the standard planar Brunn--Minkowski theorem kept as a typed premise.
theorem original_conjecture (bm : BrunnMinkowski2) (K : Set Plane)
    (hK : ConvexBody K) (hA : area K=1) (r : ℝ) (hr : 0<r) (hr' : r≤1/2) :
    Rectangle K r := prescribed_rectangle bm hK hr (by rw [hA]; exact hr')

-- The source defines folding symmetry as twice the maximal foldable area divided
-- by the original area. The cap witness in FoldingAtLeast gives the stronger
-- attainment of a fold at least the claimed bound, independently of supremum existence.
def foldingValues (K : Set Plane) : Set ℝ :=
  {a | ∃ p n : Plane,n≠0 ∧ (∀ x∈exteriorCap K p n,reflectAt p n x∈K) ∧
      a=2*area (exteriorCap K p n)/area K}
def foldingMeasure (K : Set Plane) : ℝ := sSup (foldingValues K)

theorem folding_witness_lower {K : Set Plane} (hK : ConvexBody K) {a : ℝ}
    (h : FoldingAtLeast K a) : a≤foldingMeasure K := by
  obtain ⟨p,n,hn,harea,hfold⟩ := h
  have hA := body_area_pos hK
  have hbounded : BddAbove (foldingValues K) := by
    refine ⟨2,?_⟩
    rintro z ⟨p',n',hn',hf',rfl⟩
    have hm : area (exteriorCap K p' n')≤area K :=
      measureReal_mono (fun _ hx=>hx.1) (body_finite hK)
    apply (div_le_iff₀ hA).mpr
    linarith
  have hm : 2*area (exteriorCap K p n)/area K∈foldingValues K :=
    ⟨p,n,hn,hfold,rfl⟩
  have hh : a≤2*area (exteriorCap K p n)/area K := by
    apply (le_div_iff₀ hA).mpr
    linarith
  exact hh.trans (le_csSup hbounded hm)

-- Exact combined theorem of the pinned project note, not a toy finite model.
theorem full_note (bm : BrunnMinkowski2) (cap : PublishedCapLemma) :
    (∀ K : Set Plane,ConvexBody K → ∀ R : ℝ,0<R → R≤area K/2 → Rectangle K R) ∧
    (∀ c : ℝ,1/2<c → ∃ K : Set Plane,ConvexBody K ∧ ¬Rectangle K (c*area K)) ∧
    (∀ K : Set Plane,ConvexBody K → FoldingAtLeast K (4/9)) := by
  exact ⟨fun _ hK _ hR hr=>prescribed_rectangle bm hK hR hr,
    no_larger_factor,fun _ hK=>folding_four_ninths bm cap hK⟩

theorem folding_measure_four_ninths (bm : BrunnMinkowski2) (cap : PublishedCapLemma)
    (K : Set Plane) (hK : ConvexBody K) : 4/9≤foldingMeasure K :=
  folding_witness_lower hK (folding_four_ninths bm cap hK)

#check Rectangle
#check BrunnMinkowski2
#check PublishedCapLemma
#check FoldingAtLeast
#check original_conjecture
#check prescribed_rectangle
#check no_larger_factor
#check folding_four_ninths
#check folding_measure_four_ninths
#check full_note
#print axioms original_conjecture
#print axioms prescribed_rectangle
#print axioms no_larger_factor
#print axioms folding_four_ninths
#print axioms folding_measure_four_ninths
#print axioms full_note
end
end PrescribedRectangle
