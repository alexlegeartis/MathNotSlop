import Base
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
namespace Hoehner
open MeasureTheory Set Metric
open scoped InnerProductSpace RealInnerProductSpace ENNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The Borel structure on the orthogonal group inherited from the operator
norm topology of bounded linear endomorphisms. -/
instance rotMeasurableSpace : MeasurableSpace (Rot E) :=
  MeasurableSpace.comap (fun R : Rot E => R.toContinuousLinearEquiv.toContinuousLinearMap)
    (borel (E →L[ℝ] E))

/-- Standard compact orthogonal group Haar probability and normalized spherical
measure: continuity of the action and inverse action, bi-invariance, uniform
push-forward, full support. The last field uses a nonempty open identity
neighborhood in the operator norm. These are classical Haar facts, not an
approximation or rigidity theorem. -/
structure HaarData (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] where
  ρ : Measure (Rot E)
  σ : Measure (U E)
  probR : IsProbabilityMeasure ρ
  probS : IsProbabilityMeasure σ
  right : ∀ Q : Rot E, MeasurePreserving (fun R : Rot E => Q.trans R) ρ ρ
  eval : ∀ u : U E, MeasurePreserving (fun R : Rot E => rotateUnit R u) ρ σ
  invAct : Measurable (fun z : Rot E × E => z.1.symm z.2)
  sphereInv : ∀ Q : Rot E, MeasurePreserving (rotateUnit Q) σ σ
  fullS : ∀ s : Set (U E), IsOpen s → s.Nonempty → σ s ≠ 0
  nearId : ∀ ε : ℝ, 0<ε → ∃ A : Set (Rot E), MeasurableSet A ∧ ρ A ≠ 0 ∧
      ∀ R∈A, ∀ u : U E, ‖R (u:E)-(u:E)‖ ≤ ε

/-- Measurable maximum theorem for a constant compact-valued correspondence
and the continuous linear objective. -/
structure Selector (K : Body E) where
  x : U E → E
  meas : Measurable x
  mem : ∀ u, x u ∈ K.carrier
  attains : ∀ u, ⟪x u,(u:E)⟫_ℝ = support K u

def SelectionInput (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Prop :=
  ∀ K : Body E, Nonempty (Selector K)

variable (H : HaarData E)
local instance : IsProbabilityMeasure H.ρ := H.probR
local instance : IsProbabilityMeasure H.σ := H.probS

def back (X : U E → E) (u : U E) (R : Rot E) : E := R.symm (X (rotateUnit R u))

def avg (ν : Measure (Rot E)) (X : U E → E) (u : U E) : E := ∫ R, back X u R ∂ν

include H

lemma back_meas {X : U E → E} (hX : Measurable X) (u : U E) :
    Measurable (back X u) :=
  H.invAct.comp (measurable_id.prodMk (hX.comp (H.eval u).measurable))

lemma back_integrable {ν : Measure (Rot E)} [IsFiniteMeasure ν] {X : U E → E}
    (hX : Measurable X) {C : ℝ} (hb : ∀ u, ‖X u‖ ≤ C) (u : U E) :
    Integrable (back X u) ν := by
  refine Integrable.of_bound (back_meas H hX u).aestronglyMeasurable C (ae_of_all _ ?_)
  intro R
  simpa [back] using hb (rotateUnit R u)

lemma avg_inner (ν : Measure (Rot E)) [IsFiniteMeasure ν] {X : U E → E}
    (hX : Measurable X) {C : ℝ} (hb : ∀ u, ‖X u‖≤C) (u : U E) (z : E) :
    ⟪avg ν X u,z⟫_ℝ = ∫ R, ⟪back X u R,z⟫_ℝ ∂ν := by
  calc
    ⟪avg ν X u,z⟫_ℝ = ⟪z,avg ν X u⟫_ℝ := real_inner_comm _ _
    _ = ∫ R, ⟪z,back X u R⟫_ℝ ∂ν := (integral_inner (back_integrable H hX hb u) z).symm
    _ = ∫ R, ⟪back X u R,z⟫_ℝ ∂ν := integral_congr_ae (ae_of_all _ fun R => real_inner_comm _ _)

lemma avg_stabilized {X : U E → E} (hX : Measurable X) {C : ℝ} (hb : ∀ u, ‖X u‖≤C)
    (u : U E) (Q : Rot E) (hQ : Q (u:E) = u) : Q.symm (avg H.ρ X u)=avg H.ρ X u := by
  have hre : ∀ R : Rot E, rotateUnit (Q.trans R) u = rotateUnit R u := by
    intro R
    apply Subtype.ext
    simpa [rotateUnit] using congrArg R hQ
  have he : ∀ R : Rot E, back X u (Q.trans R)=Q.symm (back X u R) := by
    intro R
    unfold back
    rw [hre]
    rfl
  have hi := integral_map (H.right Q).measurable.aemeasurable
    (f := back X u) (by rw [(H.right Q).map_eq]; exact (back_meas H hX u).aestronglyMeasurable)
  rw [(H.right Q).map_eq] at hi
  calc
    Q.symm (avg H.ρ X u) = ∫ R, Q.symm (back X u R) ∂H.ρ := by
      exact (Q.symm.toLinearIsometry.integral_comp_comm (back X u)).symm
    _ = ∫ R, back X u (Q.trans R) ∂H.ρ := integral_congr_ae (ae_of_all _ fun R => (he R).symm)
    _ = avg H.ρ X u := hi.symm

lemma avg_parallel {X : U E → E} (hX : Measurable X) {C : ℝ} (hb : ∀ u, ‖X u‖≤C)
    (u : U E) : ∃ t : ℝ, avg H.ρ X u = t • (u:E) := by
  let L : Submodule ℝ E := ℝ ∙ (u:E)
  let Q : Rot E := L.reflection
  have hQ : Q (u:E) = u := L.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self _)
  have hf := avg_stabilized H hX hb u Q hQ
  have hf' : L.reflection (avg H.ρ X u)=avg H.ρ X u := by simpa [Q] using hf
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp ((L.reflection_eq_self_iff _).mp hf')
  exact ⟨t,ht.symm⟩

lemma avg_support (K : Body E) (X : Selector K) {C : ℝ} (hb : ∀ u, ‖X.x u‖≤C)
    (u : U E) : avg H.ρ X.x u = mean H.σ K • (u:E) := by
  obtain ⟨t,ht⟩ := avg_parallel H X.meas hb u
  have hh : ⟪avg H.ρ X.x u,(u:E)⟫_ℝ = t := by
    rw [ht,real_inner_smul_left,real_inner_self_eq_norm_sq,unit_norm]
    ring
  have he : ∀ R : Rot E, ⟪back X.x u R,(u:E)⟫_ℝ = support K ((rotateUnit R u : U E):E) := by
    intro R
    rw [← X.attains (rotateUnit R u)]
    rw [back,← R.inner_map_map]
    simp
  have hsup : Measurable (fun u : U E => support K u) := by
    have Hsm : Measurable (fun u : U E => ⟪X.x u,(u:E)⟫_ℝ) :=
      continuous_inner.measurable.comp (X.meas.prodMk measurable_subtype_coe)
    exact (funext X.attains) ▸ Hsm
  have hi := integral_map (H.eval u).measurable.aemeasurable
    (f := fun u : U E => support K u) (by rw [(H.eval u).map_eq]; exact hsup.aestronglyMeasurable)
  rw [(H.eval u).map_eq] at hi
  have hEq : t = mean H.σ K := by
    rw [← hh,avg_inner H H.ρ X.meas hb u u]
    calc
      (∫ R, ⟪back X.x u R,(u:E)⟫_ℝ ∂H.ρ) = ∫ R, support K ((rotateUnit R u : U E):E) ∂H.ρ :=
        integral_congr_ae (ae_of_all _ he)
      _ = mean H.σ K := hi.symm
  rw [ht,hEq]

end
end Hoehner
