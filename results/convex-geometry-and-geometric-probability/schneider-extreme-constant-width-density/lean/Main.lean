import Density
import Interior
import Mathlib.Analysis.InnerProductSpace.PiL2
open Set
namespace CW
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
/-- Traditional slab-width extremality, with every possible width-one Minkowski summand. -/
def SlabExtreme (W : Set E) : Prop :=
  SlabWidth W ∧ ∀ (a : ℝ), 0<a → a<1 → ∀ A B : Set E, SlabWidth A → SlabWidth B →
    W = Mix a A B → ∃ t v : E, A = (fun x => x+t) '' W ∧ B = (fun x => x+v) '' W
theorem literal_extreme_iff (W : Set E) : ExtremeWidth W ↔ SlabExtreme W := by
  unfold ExtremeWidth SlabExtreme
  simp only [← width_iff_slab]
/-- Exact density question, in the attained supporting-plane formulation. -/
theorem schneider_density [Nontrivial E] (completion : CompletionInput E) (smoothing : SmoothInput E)
    {K : Set E} (hk : SlabWidth K) {ε : ℝ} (he : 0<ε) :
    ∃ W, SlabExtreme W ∧ Metric.hausdorffDist K W<ε := by
  obtain ⟨W,hW,hd⟩ := density completion smoothing ((width_iff_slab K).mpr hk) he
  exact ⟨W,(literal_extreme_iff W).mp hW,hd⟩
/-- The selected width-one body has genuine nonempty interior. -/
theorem schneider_density_body [Nontrivial E] (completion : CompletionInput E) (smoothing : SmoothInput E)
    {K : Set E} (hk : SlabWidth K) {ε : ℝ} (he : 0<ε) :
    ∃ W, SlabExtreme W ∧ (interior W).Nonempty ∧ Metric.hausdorffDist K W<ε := by
  obtain ⟨W,hW,hd⟩ := schneider_density completion smoothing hk he
  exact ⟨W,hW,slab_interior hW.1,hd⟩
/-- All Euclidean dimensions n ≥ 1, no bound on n. -/
theorem schneider_euclidean (n : ℕ) (hn : 0<n)
    (completion : CompletionInput (EuclideanSpace ℝ (Fin n)))
    (smoothing : SmoothInput (EuclideanSpace ℝ (Fin n)))
    {K : Set (EuclideanSpace ℝ (Fin n))} (hk : SlabWidth K) {ε : ℝ} (he : 0<ε) :
    ∃ W, SlabExtreme W ∧ Metric.hausdorffDist K W<ε := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  exact schneider_density completion smoothing hk he
end CW
#print axioms CW.width_iff_slab
#print axioms CW.slab_interior
#print axioms CW.body_mix
#print axioms CW.completion_face
#print axioms CW.extremal_completion
#print axioms CW.extreme_body
#print axioms CW.denseArc
#print axioms CW.derivative_gap
#print axioms CW.uniform_offset
#print axioms CW.chain_approximation
#print axioms CW.finish_from_chain
#print axioms CW.schneider_density
#print axioms CW.schneider_density_body
#print axioms CW.schneider_euclidean
