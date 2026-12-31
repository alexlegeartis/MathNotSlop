import Hilbert
import WeakCompact
import Selection
open Set Filter Function Submodule Cardinal TopologicalSpace Bornology
open scoped Cardinal Pointwise Topology
namespace Fonf
noncomputable section

-- In a second-countable space a closed subset is determined by the
-- collection of basis elements contained in its complement.
theorem closed_subsets_cardinal (X : Type) [TopologicalSpace X] [SecondCountableTopology X] :
    #({C : Set X // IsClosed C})≤𝔠 := by
  let B:=countableBasis X
  let code (C : {C : Set X // IsClosed C}) : Set B := {U | U.val⊆C.valᶜ}
  have hinj : Injective code := by
    intro C D h
    apply Subtype.ext
    apply compl_injective
    ext x; constructor
    · intro hx
      obtain ⟨U,hU,hxU,hUC⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open hx C.property.isOpen_compl
      have hh : (⟨U,hU⟩ : B)∈code C := hUC
      rw [h] at hh
      exact hh hxU
    · intro hx
      obtain ⟨U,hU,hxU,hUD⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open hx D.property.isOpen_compl
      have hh : (⟨U,hU⟩ : B)∈code D := hUD
      rw [←h] at hh
      exact hh hxU
  have hb : #B≤ℵ₀ := Cardinal.le_aleph0_iff_set_countable.mpr (countable_countableBasis X)
  calc
    _ ≤ #(Set B) := Cardinal.mk_le_of_injective hinj
    _ = 2^(#B) := Cardinal.mk_set
    _ ≤ 2^ℵ₀ := Cardinal.power_le_power_left (by norm_num) hb
    _ = 𝔠 := rfl

-- The actual closed bounded convex spanning sets to be met, not a
-- hypothetical list of at most continuum.
def SpanningFamily := {C : Set H2 // C.Nonempty ∧ IsClosed C ∧ IsBounded C ∧
  Convex ℝ C ∧ span ℝ (C-C)=⊤}

theorem spanningFamily_cardinal : #SpanningFamily≤𝔠 := by
  letI : SeparableSpace H2 := H2_separable
  letI : SecondCountableTopology H2 := inferInstance
  let f (C : SpanningFamily) : {C : Set H2 // IsClosed C} := ⟨C.val,C.property.2.1⟩
  have hf : Injective f := by intro C D h; exact Subtype.ext (congrArg (fun x : {C : Set H2 // IsClosed C}=>x.val) h)
  exact (Cardinal.mk_le_of_injective hf).trans (closed_subsets_cardinal H2)

theorem hyperplane_selection (prior : WeakCompactnessInput H2) :
    ∃ l : H2→ₗ[ℝ]ℝ,l≠0 ∧ Dense ((LinearMap.ker l : Submodule ℝ H2):Set H2) ∧
      ∀ C : Set H2,C.Nonempty→IsClosed C→IsBounded C→Convex ℝ C→span ℝ (C-C)=⊤→
        ∃ x∈supportSet C,x∈LinearMap.ker l := by
  have hcard : #SpanningFamily≤Module.rank ℝ H2 := by rw [H2_rank]; exact spanningFamily_cardinal
  have hA : #denseGenerators≤ℵ₀ := Cardinal.le_aleph0_iff_set_countable.mpr denseGenerators_countable
  obtain ⟨l,hl,hker,hall⟩:=simultaneous_hyperplane denseGenerators (fun C : SpanningFamily=>supportSet C.val)
    hA H2_rank_large hcard (fun C=>support_span prior C.property.1 C.property.2.1
      C.property.2.2.2.1 C.property.2.2.1 C.property.2.2.2.2)
  exact ⟨l,hl,denseGenerators_span_dense.mono hker,fun C hn hc hb hv hs=>
    hall ⟨C,hn,hc,hb,hv,hs⟩⟩

#print axioms closed_subsets_cardinal
#print axioms hyperplane_selection
end
end Fonf
