import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
namespace Hoehner
open MeasureTheory Set Metric
open scoped RealInnerProductSpace InnerProductSpace ENNReal
noncomputable section

abbrev U (E : Type*) [NormedAddCommGroup E] := Metric.sphere (0:E) 1
abbrev Rot (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] := E ≃ₗᵢ[ℝ] E

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

@[simp] lemma unit_norm (u : U E) : ‖(u:E)‖=1 := by
  simpa [Metric.mem_sphere,dist_zero_right] using u.property

def asUnit (u:E) (hu:‖u‖=1) : U E := ⟨u,by simpa [Metric.mem_sphere,dist_zero_right] using hu⟩

@[simp] lemma asUnit_coe (u:E) (hu:‖u‖=1) : ((asUnit u hu : U E):E)=u := rfl

def rotateUnit (R : Rot E) (u : U E) : U E := asUnit (R u) (by simp)
@[simp] lemma rotateUnit_coe (R : Rot E) (u : U E) : ((rotateUnit R u : U E):E)=R u := rfl

def chord (X : U E → E) (u v : U E) : Prop :=
  ∃ t : ℝ, X u-X v=t • ((u:E)-(v:E))

lemma chord_refl (X : U E → E) (u : U E) : chord X u u := ⟨0,by simp⟩

structure Body (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  carrier : Set E
  compact : IsCompact carrier
  convex : Convex ℝ carrier
  interior_nonempty : (interior carrier).Nonempty

lemma Body.nonempty (K : Body E) : K.carrier.Nonempty := K.interior_nonempty.mono interior_subset

def support (K : Body E) (u:E) : ℝ := sSup ((fun x:E => ⟪x,u⟫_ℝ) '' K.carrier)

def score {N : ℕ} [NeZero N] (a : Fin N → E) (u:E) : ℝ :=
  (Finset.univ.image (fun i => ⟪a i,u⟫_ℝ)).max' (Finset.univ_nonempty.image _)

variable [MeasurableSpace E] [BorelSpace E]

def mean (σ : Measure (U E)) (K : Body E) : ℝ := ∫ u : U E, support K u ∂σ

def polyMean (σ : Measure (U E)) {N : ℕ} [NeZero N] (a : Fin N → E) : ℝ :=
  ∫ u : U E, score a u ∂σ

def feasible (K : Body E) (N : ℕ) := {a : Fin N → E | ∀ i, a i ∈ K.carrier}

def optimum (σ : Measure (U E)) (K : Body E) (N : ℕ) [NeZero N] : ℝ :=
  sSup (polyMean σ '' feasible K N)

end
end Hoehner
