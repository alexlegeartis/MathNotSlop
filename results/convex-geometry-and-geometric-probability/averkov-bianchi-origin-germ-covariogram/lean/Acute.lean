import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Instances.Real.Lemmas
open Set Metric

theorem uniform_acute {X S : Type*} [MetricSpace X] [TopologicalSpace S] [CompactSpace S]
    {L : Set X} (hL : IsCompact L)
    (touch : X → S → Prop) (ht : IsClosed {z : X × S | touch z.1 z.2})
    (unique : ∀ p ∈ L, ∀ u v, touch p u → touch p v → u = v)
    (dot : S → S → ℝ) (hd : Continuous (fun z : S × S => dot z.1 z.2))
    (pos : ∀ u, 0 < dot u u) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ cthickening δ L, ∀ u v, touch p u → touch p v → 0 < dot u v := by
  let B : Set (X × S × S) := {z | touch z.1 z.2.1 ∧ touch z.1 z.2.2 ∧ dot z.2.1 z.2.2 ≤ 0}
  have hb : IsClosed B :=
    (ht.preimage (continuous_fst.prodMk continuous_snd.fst)).inter
      ((ht.preimage (continuous_fst.prodMk continuous_snd.snd)).inter
        (isClosed_le (hd.comp continuous_snd) continuous_const))
  have ho : IsOpen (Prod.fst '' B)ᶜ := (isClosedMap_fst_of_compactSpace B hb).isOpen_compl
  have sub : L ⊆ (Prod.fst '' B)ᶜ := by
    rintro _ hp ⟨⟨p,u,v⟩, ⟨hu,hv,hle⟩, rfl⟩
    exact (not_lt_of_ge hle) (by change 0 < dot u v; rw [unique p hp u v hu hv]; exact pos v)
  obtain ⟨δ,hδ,hi⟩ := hL.exists_cthickening_subset_open ho sub
  exact ⟨δ,hδ,fun p hp u v hu hv => lt_of_not_ge fun h =>
    hi hp ⟨(p,u,v), ⟨hu,hv,h⟩, rfl⟩⟩
