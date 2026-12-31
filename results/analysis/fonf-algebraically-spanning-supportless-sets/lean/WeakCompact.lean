import SupportSpan
import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import Mathlib.Analysis.LocallyConvex.SeparatingDual
open Set Filter Function Submodule Metric Bornology
open scoped Pointwise Topology
namespace Fonf
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

-- Standard weak compactness theorem for closed bounded convex subsets of
-- a reflexive Banach space (in particular the actual real Hilbert space).
-- The type refers to Mathlib's exact weak topology, not a surrogate.
def WeakCompactnessInput (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] : Prop :=
  ∀ C : Set H,IsClosed C→IsBounded C→Convex ℝ C→
    IsCompact ((toWeakSpace ℝ H) '' C)

-- Locally state the standard separation-of-points consequence:
-- this is the exact proof used in Mathlib.Analysis.LocallyConvex.WeakSpace
-- (that optional module is not in the initial cache).
theorem weak_t2 : T2Space (WeakSpace ℝ H) :=
  (WeakBilin.isEmbedding (B := (topDualPairing ℝ H).flip) fun _ _ h => by
    by_contra hne
    obtain ⟨f, hf⟩ := SeparatingDual.exists_separating_of_ne (R := ℝ) hne
    exact hf (DFunLike.congr_fun h f)).t2Space

theorem difference_closed_of_weak_compact {C : Set H}
    (hC : IsCompact ((toWeakSpace ℝ H) '' C)) : IsClosed (C-C) := by
  letI : T2Space (WeakSpace ℝ H) := weak_t2
  let Cw : Set (WeakSpace ℝ H) := (toWeakSpace ℝ H) '' C
  have hc : IsCompact Cw := hC
  have hd : IsCompact ((fun p : WeakSpace ℝ H × WeakSpace ℝ H=>p.1-p.2) '' (Cw×ˢCw)) :=
    (hc.prod hc).image (continuous_fst.sub continuous_snd)
  have he : C-C = (toWeakSpace ℝ H) ⁻¹' ((fun p : WeakSpace ℝ H × WeakSpace ℝ H=>p.1-p.2) '' (Cw×ˢCw)) := by
    ext x; constructor
    · rintro ⟨a,ha,b,hb,rfl⟩
      exact ⟨(toWeakSpace ℝ H a,toWeakSpace ℝ H b),⟨⟨a,ha,rfl⟩,⟨b,hb,rfl⟩⟩,by simp⟩
    · rintro ⟨⟨a,b⟩,⟨⟨a',ha,rfl⟩,⟨b',hb,rfl⟩⟩,he⟩
      exact ⟨a',ha,b',hb,(toWeakSpace ℝ H).injective (by simpa using he)⟩
  rw [he]
  exact hd.isClosed.preimage (toWeakSpaceCLM ℝ H).continuous

theorem weak_functional_continuous (g : H→L[ℝ]ℝ) :
    Continuous (fun x : WeakSpace ℝ H=>g ((toWeakSpace ℝ H).symm x)) :=
  WeakBilin.eval_continuous (topDualPairing ℝ H).flip g

theorem maximum_of_weak_compact {C : Set H}
    (hC : IsCompact ((toWeakSpace ℝ H) '' C)) (hne : C.Nonempty) (g : H→L[ℝ]ℝ) :
    ∃ x∈C,∀ y∈C,g y≤g x := by
  obtain ⟨xw,⟨x,hx,rfl⟩,hm⟩:=hC.exists_isMaxOn (hne.image _) (weak_functional_continuous g).continuousOn
  exact ⟨x,hx,fun y hy=>by simpa using hm (show toWeakSpace ℝ H y ∈ (toWeakSpace ℝ H) '' C from ⟨y,hy,rfl⟩)⟩

theorem support_span [CompleteSpace H] (prior : WeakCompactnessInput H) {C : Set H}
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C) (hbound : IsBounded C)
    (hspan : span ℝ (C-C)=⊤) :
    span ℝ (supportSet C)=⊤ :=
  support_span_of_difference_closed hne hconv hbound
    (difference_closed_of_weak_compact (prior C hclosed hbound hconv)) hspan

#print axioms weak_t2
#print axioms difference_closed_of_weak_compact
#print axioms maximum_of_weak_compact
#print axioms support_span
end
end Fonf
