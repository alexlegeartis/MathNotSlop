import Boundary
import Mathlib.LinearAlgebra.Dimension.Constructions
noncomputable section
namespace BLBoundary
variable {W : Type*} [AddCommGroup W] [Module ℝ W] [Module.Finite ℝ W]
lemma span_two_le (x y : W) : Module.finrank ℝ (Submodule.span ℝ ({x,y}:Set W))≤2 := by
  classical
  have H := finrank_span_finset_le_card (R:=ℝ) ({x,y}:Finset W)
  have H' : ({x,y}:Finset W).card≤2 := (Finset.card_insert_le _ _).trans (by simp)
  refine (Submodule.finrank_mono (Submodule.span_mono (show ({x,y}:Set W) ⊆ ↑({x,y}:Finset W) by intro z hz; simpa using hz))).trans (H.trans H')
lemma span_one_le (x : W) : Module.finrank ℝ (Submodule.span ℝ ({x}:Set W))≤1 := by
  classical
  refine (Submodule.finrank_mono (Submodule.span_mono (show ({x}:Set W) ⊆ ↑({x}:Finset W) by intro z hz; simpa using hz))).trans ?_
  exact (finrank_span_finset_le_card (R:=ℝ) ({x}:Finset W)).trans (by simp)
lemma endpoint_rank (x y : W) (a : ℝ) (h : y=a • x) : Module.finrank ℝ (Submodule.span ℝ ({x,y}:Set W))≤1 := by
  have H : Submodule.span ℝ ({x,y}:Set W)≤Submodule.span ℝ ({x}:Set W) := by
    apply Submodule.span_le.mpr
    intro z hz; rcases Set.mem_insert_iff.mp hz with rfl|hz
    · exact Submodule.subset_span (by simp)
    · have hzy : z=y := Set.mem_singleton_iff.mp hz; subst z; exact endpoints x y a h
  exact (Submodule.finrank_mono H).trans (span_one_le x)
lemma polygon_rank (v : ℕ→W) (N : ℕ)
    (recEq : ∀ i, i+2<N → ∃ a b : ℝ, 0<b ∧ v (i+1)=a • v i+b • v (i+2)) :
    Module.finrank ℝ (Submodule.span ℝ {z | ∃ j<N, v j=z})≤2 := by
  have H : Submodule.span ℝ {z | ∃ j<N, v j=z}≤Submodule.span ℝ ({v 0,v 1}:Set W) := by
    apply Submodule.span_le.mpr; rintro _ ⟨j,hj,rfl⟩; exact polygon v N recEq j hj
  exact (Submodule.finrank_mono H).trans (span_two_le (v 0) (v 1))
end BLBoundary
