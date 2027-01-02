import Periods
import Mathlib.Topology.Maps.Proper.Basic
open Set Function Topology TopologicalSpace
namespace FGP
variable {K Z : Type*} [TopologicalSpace K] [TopologicalSpace Z]
  {f : K → K} {F : Z → Z} {i : K → Z}
lemma image_period_eq (hi : Injective i) (h : Semiconj i f F) (L : Set K) :
    minimalPeriod (fun A : Set Z => F '' A) (i '' L) =
    minimalPeriod (fun A : Set K => f '' A) L := by
  have hs : Semiconj (fun A : Set K => i '' A) (fun A => f '' A) (fun A => F '' A) := by
    intro A
    change i '' (f '' A) = F '' (i '' A)
    rw [← image_comp,← image_comp,show i ∘ f = F ∘ i from funext h]
  apply Nat.dvd_antisymm
  · exact ((isPeriodicPt_minimalPeriod _ L).map hs).minimalPeriod_dvd
  · let n := minimalPeriod (fun A : Set Z => F '' A) (i '' L)
    have e := hs.iterate_right n L
    have hh : IsPeriodicPt (fun A : Set K => f '' A) n L := by
      change (fun A : Set K => f '' A)^[n] L = L
      apply (Set.image_injective.mpr hi)
      exact e.trans (isPeriodicPt_minimalPeriod _ _)
    exact hh.minimalPeriod_dvd
lemma preserve_periods (hi : IsEmbedding i) (h : Semiconj i f F) :
    PeriodSet f ⊆ PeriodSet F := by
  rintro d ⟨hd,L,ne,c,e⟩
  exact ⟨hd,i '' L,ne.image _,c.image hi.continuous,
    (image_period_eq hi.injective h L).trans e⟩
lemma inner_period [CompactSpace K] [T2Space Z] (hi : IsEmbedding i)
    (h : Semiconj i f F) {L : Set Z} (ne : L.Nonempty) (c : IsCompact L)
    (sub : L ⊆ range i) (pos : 0 < minimalPeriod (fun A : Set Z => F '' A) L) :
    minimalPeriod (fun A : Set Z => F '' A) L ∈ PeriodSet f := by
  have e : i '' (i ⁻¹' L) = L := image_preimage_eq_of_subset sub
  have ne' : (i ⁻¹' L).Nonempty := by
    obtain ⟨x,hx⟩ := ne
    obtain ⟨y,rfl⟩ := sub hx
    exact ⟨y,hx⟩
  refine ⟨pos,i ⁻¹' L,ne',(c.isClosed.preimage hi.continuous).isCompact,?_⟩
  rw [← image_period_eq hi.injective h,e]
end FGP
