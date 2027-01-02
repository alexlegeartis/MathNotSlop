import Base
import Periods
import Mathlib.Topology.Sets.VietorisTopology
open Set TopologicalSpace Topology Function
namespace FGP
variable {X : Type*} [TopologicalSpace X]
/-- Actual homeomorphism of the nonempty compact hyperspace with the Vietoris topology. -/
def inducedHomeo (g : X ≃ₜ X) : NonemptyCompacts X ≃ₜ NonemptyCompacts X where
  toFun := NonemptyCompacts.map (⇑g) g.continuous
  invFun := NonemptyCompacts.map (⇑g.symm) g.symm.continuous
  left_inv := by
    intro L
    apply NonemptyCompacts.ext
    simp [← image_comp]
  right_inv := by
    intro L
    apply NonemptyCompacts.ext
    simp [← image_comp]
  continuous_toFun := g.continuous.nonemptyCompacts_map
  continuous_invFun := g.symm.continuous.nonemptyCompacts_map
lemma compact_period (f : X→X) (hf : Continuous f) (L : NonemptyCompacts X) :
    minimalPeriod (NonemptyCompacts.map f hf) L =
      minimalPeriod (fun A : Set X => f '' A) (L : Set X) := by
  let c : NonemptyCompacts X→Set X := (↑)
  have hc : Injective c := SetLike.coe_injective
  have hs : Semiconj c (NonemptyCompacts.map f hf) (fun A : Set X=>f '' A) := fun _=>rfl
  apply Nat.dvd_antisymm
  · let n := minimalPeriod (fun A : Set X=>f '' A) (L : Set X)
    apply IsPeriodicPt.minimalPeriod_dvd
    change (NonemptyCompacts.map f hf)^[n] L = L
    apply hc
    exact (hs.iterate_right n L).trans (isPeriodicPt_minimalPeriod _ _)
  · exact ((isPeriodicPt_minimalPeriod _ L).map hs).minimalPeriod_dvd
lemma periodSet_hyperspace {f : X→X} (hf : Continuous f) :
    PeriodSet f = {d|0<d ∧ ∃ L : NonemptyCompacts X,
      minimalPeriod (NonemptyCompacts.map f hf) L=d} := by
  ext d
  constructor
  · rintro ⟨hd,L,ne,hc,e⟩
    let A : NonemptyCompacts X := ⟨⟨L,hc⟩,ne⟩
    exact ⟨hd,A,(compact_period f hf A).trans e⟩
  · rintro ⟨hd,A,e⟩
    exact ⟨hd,A,A.nonempty,A.isCompact,(compact_period f hf A).symm.trans e⟩
theorem periodSet_inducedHomeo (g : X ≃ₜ X) :
    PeriodSet (⇑g) = {d|0<d ∧ ∃ L : NonemptyCompacts X,
      minimalPeriod (⇑(inducedHomeo g)) L=d} := periodSet_hyperspace g.continuous
end FGP
