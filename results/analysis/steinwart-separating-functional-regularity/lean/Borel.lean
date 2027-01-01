import Normalize
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Compactness.Lindelof

open MeasureTheory Set Filter
open scoped Topology
namespace Steinwart
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual weak-star topology (initial topology of every evaluation).
    A wrapper keeps it distinct from the norm topology. -/
structure WeakStar (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  val : E →L[ℝ] ℝ

instance : TopologicalSpace (WeakStar E) := TopologicalSpace.induced
  (fun f : WeakStar E => (fun x : E => f.val x)) inferInstance
instance : MeasurableSpace (WeakStar E) := borel _
instance : BorelSpace (WeakStar E) := ⟨rfl⟩

/-- All operator norm sublevel sets of a pointwise continuous family are closed,
    even when E is not separable. -/
theorem norm_sublevel_closed {X : Type*} [TopologicalSpace X]
    (F : X → E →L[ℝ] ℝ) (hc : ∀ x : E, Continuous (fun r => F r x)) (c : ℝ) :
    IsClosed {r : X | ‖F r‖ ≤ c} := by
  by_cases hn : 0 ≤ c
  · have heq : {r : X | ‖F r‖ ≤ c} = ⋂ x : E, {r : X | ‖F r x‖ ≤ c*‖x‖} := by
      ext r
      simp only [mem_ofPred_eq,mem_iInter]
      constructor
      · intro h x
        exact ((F r).le_opNorm x).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
      · exact ContinuousLinearMap.opNorm_le_bound _ hn
    rw [heq]
    exact isClosed_iInter (fun x => isClosed_le (hc x).norm continuous_const)
  · have he : {r : X | ‖F r‖ ≤ c} = ∅ := by
      ext r
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      linarith [norm_nonneg (F r)]
    rw [he]
    exact isClosed_empty

theorem norm_measurable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (F : X → E →L[ℝ] ℝ) (hc : ∀ x : E, Continuous (fun r => F r x)) :
    Measurable (fun r => ‖F r‖) := by
  apply measurable_of_Ioi
  intro c
  have he : (fun r => ‖F r‖) ⁻¹' Ioi c = {r : X | ‖F r‖ ≤ c}ᶜ := by
    ext r
    simp
  rw [he]
  exact (norm_sublevel_closed F hc c).measurableSet.compl

/-- The pointwise continuous F may be multiplied by any real Borel scalar.
    The joint map (r,a) ↦ a F(r) is weak-star continuous. -/
theorem weak_borel_scaled {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X]
    (F : X → E →L[ℝ] ℝ) (hc : ∀ x : E, Continuous (fun r => F r x))
    (a : X → ℝ) (ha : Measurable a) :
    Measurable (fun r : X => (⟨a r • F r⟩ : WeakStar E)) := by
  have hcont : Continuous (fun y : X×ℝ => (⟨y.2 • F y.1⟩ : WeakStar E)) := by
    apply continuous_induced_rng.2
    apply continuous_pi
    intro x
    change Continuous (fun y : X×ℝ => y.2 * F y.1 x)
    exact continuous_snd.mul ((hc x).comp continuous_fst)
  exact hcont.measurable.comp (measurable_id.prodMk ha)

local instance : MeasurableSpace (E →L[ℝ] ℝ) := borel _
local instance : BorelSpace (E →L[ℝ] ℝ) := ⟨rfl⟩

theorem norm_borel_family {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace.SeparableSpace (E →L[ℝ] ℝ)]
    (F : X → E →L[ℝ] ℝ) (hc : ∀ x : E, Continuous (fun r => F r x)) :
    Measurable F := by
  have hb (w : E →L[ℝ] ℝ) (δ : ℝ) : MeasurableSet (F ⁻¹' Metric.ball w δ) := by
    have hm := norm_measurable (fun r => F r - w) (fun x => by
      change Continuous ((fun r => F r x) - (fun _ => w x))
      exact (hc x).sub continuous_const)
    convert hm (measurableSet_Iio (a := δ)) using 1
    ext r
    simp only [mem_preimage,Metric.mem_ball,dist_eq_norm,mem_Iio]
  apply measurable_of_isOpen
  intro U hU
  let I := {v : (E →L[ℝ] ℝ) × ℝ | Metric.ball v.1 v.2 ⊆ U}
  let V : I → Set (E →L[ℝ] ℝ) := fun v => Metric.ball v.val.1 v.val.2
  have hcov : U ⊆ ⋃ i : I, V i := by
    intro w hw
    obtain ⟨δ,hδ,hs⟩ := Metric.isOpen_iff.mp hU w hw
    exact mem_iUnion.2 ⟨⟨(w,δ),hs⟩,Metric.mem_ball_self hδ⟩
  obtain ⟨S,hSc,hS⟩ := (HereditarilyLindelofSpace.isLindelof U).elim_countable_subcover V
    (fun _ => Metric.isOpen_ball) hcov
  have heq : F ⁻¹' U = ⋃ i ∈ S, F ⁻¹' V i := by
    ext y
    constructor
    · intro hy
      rcases mem_iUnion.1 (hS hy) with ⟨i,hi⟩
      rcases mem_iUnion.1 hi with ⟨hiS,hiy⟩
      exact mem_iUnion.2 ⟨i,mem_iUnion.2 ⟨hiS,hiy⟩⟩
    · intro hy
      rcases mem_iUnion.1 hy with ⟨i,hi⟩
      rcases mem_iUnion.1 hi with ⟨hiS,hiy⟩
      exact i.property hiy
  rw [heq]
  exact MeasurableSet.biUnion hSc (fun i _ => hb i.val.1 i.val.2)

namespace Family
variable (D : Family E) (m : E) (hm : m ∈ D.B) (hlo : ∀ r ∈ D.J, D.G m < r)

theorem norm_borel_anchor (hc : ∀ x : E, ContinuousOn (fun r => D.K m r x) D.J) :
    Measurable (fun r : D.J => ‖D.K m r‖) :=
  norm_measurable (fun r : D.J => D.K m r) (fun x => (hc x).domRestrict)

include hm hlo in
theorem Z_borel_weak (hc : ∀ x : E, ContinuousOn (fun r => D.K m r x) D.J) :
    Measurable (fun r : D.J => (⟨D.Z r⟩ : WeakStar E)) := by
  have hm' := (D.norm_borel_anchor m hc).inv
  have h := weak_borel_scaled (fun r : D.J => D.K m r) (fun x => (hc x).domRestrict)
    (fun r : D.J => ‖D.K m r‖⁻¹) hm'
  have heq : (fun r : D.J => (⟨D.Z r⟩ : WeakStar E)) =
      fun r : D.J => (⟨‖D.K m r‖⁻¹ • D.K m r⟩ : WeakStar E) := by
    funext r
    congr 1
    ext x
    simp only [ContinuousLinearMap.smul_apply,smul_eq_mul]
    rw [D.normalize m hm hlo r r.property x,div_eq_mul_inv,mul_comm]
  rw [heq]
  exact h

include hm hlo in
theorem Z_borel_norm [TopologicalSpace.SeparableSpace (E →L[ℝ] ℝ)]
    (hc : ∀ x : E, ContinuousOn (fun r => D.K m r x) D.J) :
    Measurable (fun r : D.J => D.Z r) := by
  have hm' := (D.norm_borel_anchor m hc).inv
  have hK := norm_borel_family (fun r : D.J => D.K m r) (fun x => (hc x).domRestrict)
  have heq : (fun r : D.J => D.Z r) =
      fun r : D.J => ‖D.K m r‖⁻¹ • D.K m r := by
    funext r
    ext x
    simp only [ContinuousLinearMap.smul_apply,smul_eq_mul]
    rw [D.normalize m hm hlo r r.property x,div_eq_mul_inv,mul_comm]
  rw [heq]
  exact hm'.smul hK

end Family
end
end Steinwart
