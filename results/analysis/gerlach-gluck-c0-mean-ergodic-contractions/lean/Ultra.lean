import Mathlib.Topology.Compactification.StoneCech
open Filter Topology Set
namespace GG
theorem compact_of_ultra {A Y : Type*} [TopologicalSpace Y] [T3Space Y]
    (f : A → Y) (h : ∀ u : Ultrafilter A, ∃ y, Tendsto f (u : Filter A) (𝓝 y)) :
    IsCompact (closure (range f)) := by
  have hc : Continuous (Ultrafilter.extend f) := by
    letI : TopologicalSpace A := ⊥
    haveI : DiscreteTopology A := ⟨rfl⟩
    apply isDenseInducing_pure.continuous_extend
    intro u
    obtain ⟨y,hy⟩ := h u
    exact ⟨y,hy.mono_left (ultrafilter_comap_pure_nhds u)⟩
  have hk := isCompact_range hc
  apply hk.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hk.isClosed
  rintro _ ⟨a,rfl⟩
  exact ⟨pure a,ultrafilter_extend_pure f a⟩
end GG
