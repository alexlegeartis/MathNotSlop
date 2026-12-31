import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Order.OrderClosed
open Set
namespace SOJ
theorem dense_sep {X P : Type*} [TopologicalSpace X] [TopologicalSpace P]
    {K : Set X} (hk : IsCompact K) {D : Set P} (hd : Dense D)
    (F : P → X → ℝ) (hc : Continuous (fun p : P × X => F p.1 p.2))
    (x : X) (p : P) (hx : 0 < F p x) (hs : ∀ y ∈ K, F p y < 0) :
    ∃ q ∈ D, 0 < F q x ∧ ∀ y ∈ K, F q y < 0 := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let bad : Set (P × K) := {z | 0 ≤ F z.1 z.2}
  have hb : IsClosed bad := isClosed_le continuous_const
    (hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  have ho : IsOpen {q : P | 0 < F q x} :=
    isOpen_lt continuous_const (hc.comp (continuous_id.prodMk continuous_const))
  have hn : p ∉ Prod.fst '' bad := by
    rintro ⟨⟨q,y⟩,hy,rfl⟩
    exact (hs y y.property).not_ge hy
  obtain ⟨q,hq,hxq,hgood⟩ := hd.exists_mem_open
    (ho.inter (isClosedMap_fst_of_compactSpace bad hb).isOpen_compl) ⟨p,hx,hn⟩
  refine ⟨q,hq,hxq,fun y hy => lt_of_not_ge fun h => ?_⟩
  exact hgood ⟨(q,⟨y,hy⟩),h,rfl⟩
end SOJ
