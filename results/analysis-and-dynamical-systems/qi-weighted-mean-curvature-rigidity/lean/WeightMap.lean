import Weight
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic
namespace Qi
open MeasureTheory Set Filter
open scoped ENNReal
lemma weight_map {p z : ℝ → ℝ} {x y : ℝ} (hp : Integrable p)
    (hn : ∀ u, 0 ≤ p u) (hxy : x ≤ y) :
    Measure.map (prim p z 0) (weight p x y) =
    volume.restrict (Ioc (prim p z 0 x) (prim p z 0 y)) := by
  let P := prim p z 0
  have hc : Continuous P := by unfold P; rw [P_eq]; exact hp.continuous_primitive 0
  have hm : Monotone P := P_mono hp hn
  letI := weight_finite hp hn x y
  change Measure.map P (weight p x y) = volume.restrict (Ioc (P x) (P y))
  apply Measure.ext_of_Iic
  intro t
  have ms : MeasurableSet (P ⁻¹' Iic t) := hc.measurable measurableSet_Iic
  rw [Measure.map_apply hc.measurable measurableSet_Iic,Measure.restrict_apply measurableSet_Iic]
  unfold weight
  rw [withDensity_apply _ ms, Measure.restrict_restrict ms]
  by_cases h : P x ≤ t
  · let L := Icc x y ∩ P ⁻¹' Iic t
    have hn' : L.Nonempty := ⟨x,⟨le_rfl,hxy⟩,h⟩
    have hk : IsCompact L := isCompact_Icc.inter_right (isClosed_Iic.preimage hc)
    obtain ⟨r,hr⟩ := hk.exists_isGreatest hn'
    have xr : x ≤ r := hr.1.1.1
    have ry : r ≤ y := hr.1.1.2
    have rt : P r ≤ t := hr.1.2
    have e : P r = min t (P y) := by
      refine le_antisymm (le_min rt (hm ry)) ?_
      obtain ⟨s,hs,es⟩ := intermediate_value_Icc hxy hc.continuousOn
        (show min t (P y) ∈ Icc (P x) (P y) from ⟨le_min h (hm hxy),min_le_right _ _⟩)
      have sr : s ≤ r := hr.2 (show s ∈ L from ⟨hs,es.le.trans (min_le_left _ _)⟩)
      exact es.ge.trans (hm sr)
    have e1 : (P ⁻¹' Iic t) ∩ Ioc x y = Ioc x r := by
      ext u
      constructor
      · rintro ⟨hu,h1,h2⟩
        exact ⟨h1,hr.2 (show u ∈ L from ⟨⟨h1.le,h2⟩,hu⟩)⟩
      · rintro ⟨h1,h2⟩
        exact ⟨(hm h2).trans rt,h1,h2.trans ry⟩
    have e2 : Iic t ∩ Ioc (P x) (P y) = Ioc (P x) (P r) := by
      rw [e]; ext u; simp only [mem_inter_iff,mem_Iic,mem_Ioc,le_min_iff]; tauto
    rw [e1,e2,Real.volume_Ioc,← ofReal_integral_eq_lintegral_ofReal hp.restrict
      (Eventually.of_forall hn),← intervalIntegral.integral_of_le xr,← mass_eq (z:=z) hp]
    rfl
  · have e1 : (P ⁻¹' Iic t) ∩ Ioc x y = ∅ :=
      eq_empty_of_forall_notMem fun u hu => h ((hm hu.2.1.le).trans hu.1)
    have e2 : Iic t ∩ Ioc (P x) (P y) = ∅ :=
      eq_empty_of_forall_notMem fun u hu => h (hu.2.1.le.trans hu.1)
    simp [e1,e2]
end Qi
