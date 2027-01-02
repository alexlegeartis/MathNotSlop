import DivisorResult
import Hyperspace
open Set TopologicalSpace Topology Function
namespace FGP
theorem finite_periods_hyperspace (P : Finset ℕ) (hP : P.Nonempty) (hp : ∀ p∈P,0<p) :
    ∃ (Z : Type) (t : TopologicalSpace Z) (g : @Homeomorph Z Z t t),
      letI : TopologicalSpace Z := t
      Cantor Z ∧ {d|0<d ∧ ∃ L : NonemptyCompacts Z,
        minimalPeriod (⇑(inducedHomeo g)) L=d} = DivisorSet P := by
  obtain ⟨Z,t,g,hC,hQ⟩ := finite_periods P hP hp
  letI : TopologicalSpace Z := t
  exact ⟨Z,t,g,hC,(periodSet_inducedHomeo g).symm.trans hQ⟩
universe u
/-- Clopen-basis formulation without taking total disconnectedness as a separate input. -/
theorem literal_extension_zd {K : Type u} [TopologicalSpace K] [CompactSpace K]
    [MetrizableSpace K] [Nonempty K] (hK : ZD K) {f : K→K} (hf : Continuous f) :
    ∃ (Z : Type u) (t : TopologicalSpace Z) (F : Z→Z) (i : K→Z),
      letI : TopologicalSpace Z := t
      Cantor Z ∧ Extended f F i := by
  letI : TotallyDisconnectedSpace K := zd_iff_disconnected.mp hK
  exact extension hf
theorem onto_extension_zd {K : Type u} [TopologicalSpace K] [CompactSpace K]
    [MetrizableSpace K] [Nonempty K] (hK : ZD K) {f : K→K}
    (hf : Continuous f) (hs : Surjective f) :
    ∃ (Z : Type u) (t : TopologicalSpace Z) (F : Z→Z) (i : K→Z),
      letI : TopologicalSpace Z := t
      Cantor Z ∧ Extended f F i ∧ Strong F i ∧ ExternalOrbit (range i) F ∧
      (∀ z∉range i, ∃! v : ℤ→Z, FullOrbit F v ∧ v 0=z) ∧
      (Function.Injective f → ∃ H : Z ≃ₜ Z, ⇑H=F) := by
  letI : TotallyDisconnectedSpace K := zd_iff_disconnected.mp hK
  exact onto_extension hf hs
end FGP
