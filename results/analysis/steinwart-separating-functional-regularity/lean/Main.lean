import SourceDomain
import ExtraExample
import DensityLevel
import KernelDistance
import GlobalGlue

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Steinwart
noncomputable section

/-- All the local and global abstract regularity assertions. The oriented family
    is the established one of Steinwart Thm.2.4; LevelSpan is the exact earlier
    Lemma 6.9 in H. No novelty is assumed in either input. -/
theorem anchored_regularity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : Family E) (hI : D.J = interior (D.G '' D.B))
    (C : ℝ) (hC : 0 ≤ C) (hcone : ConeBound D.B C)
    (hdense : Dense (Submodule.span ℝ D.B : Set E))
    (hspan : D.LevelSpan) :
    (∀ a b m p, ∀ hsub : Icc a b ⊆ D.J, m ∈ D.B → p ∈ D.B →
        D.G m < a → a ≤ b → b < D.G p →
        let D' := D.restrict (Icc a b) hsub
        (∀ x : E, ContinuousOn (fun r => D.K m r x) (Icc a b)) ∧
        (D'.AllG5 ↔ ContinuousOn (fun r => ‖D.K m r‖) (Icc a b)) ∧
        (ContinuousOn (fun r => ‖D.K m r‖) (Icc a b) ↔
          ∀ x : E, ContinuousOn (fun r => D.Z r x) (Icc a b))) ∧
    (D.AllG5 ↔ ∀ x : E, ContinuousOn (fun r => D.Z r x) D.J) ∧
    Measurable (fun r : D.J => (⟨D.Z r⟩ : WeakStar E)) := by
  refine ⟨?_,D.global_G5_iff hI C hC hcone hdense hspan (unit_distance E),
    D.global_weak_borel hI C hC hcone hdense⟩
  intro a b m p hsub hm hp hma hab hbp
  let D' := D.restrict (Icc a b) hsub
  have hlo : ∀ s ∈ D'.J, D'.G m < s := fun s hs => hma.trans_le hs.1
  have hhi : ∀ s ∈ D'.J, s < D'.G p := fun s hs => hs.2.trans_lt hbp
  have hc := D'.weak_cont m p hm hp hlo hhi a b ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩
    (fun s hs => hs) C hC hcone hdense
  have hs' : D'.LevelSpan := fun s hs => hspan s (hsub hs)
  exact ⟨hc,D'.local_G5_norm m hm hlo hs' hdense (unit_distance E) hc,
    D'.local_norm_weak_iff m hm hlo hc⟩

local instance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    MeasurableSpace (E →L[ℝ] ℝ) := borel _
local instance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    BorelSpace (E →L[ℝ] ℝ) := ⟨rfl⟩

theorem norm_borel_companion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace.SeparableSpace (E →L[ℝ] ℝ)]
    (D : Family E) (hI : D.J = interior (D.G '' D.B))
    (C : ℝ) (hC : 0 ≤ C) (hcone : ConeBound D.B C)
    (hdense : Dense (Submodule.span ℝ D.B : Set E)) :
    Measurable (fun r : D.J => D.Z r) :=
  D.global_norm_borel hI C hC hcone hdense

/-- For every probability space and actual conjugate-exponent integral duality,
    the finite-q result on the whole bounded-density domain includes G5. -/
theorem finite_p_regularity {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : p ≠ ∞) (hq : q ≠ ∞)
    (D : Family (Lp ℝ p ν)) (P : Duality ν p q)
    (hB : D.B = Densities ν p) (hI : D.J = interior (D.G '' D.B)) :
    ContinuousOn D.Z D.J ∧ D.AllG5 := by
  have hcone : ConeBound D.B 2 := hB ▸ cone_bound_dense_domain ν p
  have hdense : Dense (Submodule.span ℝ D.B : Set (Lp ℝ p ν)) := hB ▸ span_dense ν p hp
  have hc := all_lp_strong ν p q D P hq hB hI 2 (by norm_num) hcone hdense
  have hspan := density_levelSpan ν p D hB hI
  refine ⟨hc,(D.global_G5_iff hI 2 (by norm_num) hcone hdense hspan
    (unit_distance (Lp ℝ p ν))).2 ?_⟩
  intro x
  exact ((ContinuousLinearMap.apply ℝ ℝ x).continuous.comp_continuousOn hc)

theorem endpoint_regular {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    (D : Family (Lp ℝ 1 ν)) (P : Duality ν 1 ∞) (hB : D.B = Densities ν 1)
    (hI : D.J = interior (D.G '' D.B)) :
    Set.Countable {r ∈ D.J | ∃ x : Lp ℝ 1 ν, ¬ ContinuousWithinAt (fun s => D.Z s x) D.J r} := by
  have hcone : ConeBound D.B 2 := hB ▸ cone_bound_dense_domain ν 1
  have hdense : Dense (Submodule.span ℝ D.B : Set (Lp ℝ 1 ν)) := hB ▸ span_dense ν 1 ENNReal.one_ne_top
  exact all_endpoint_countable ν D P hB hI 2 (by norm_num) hcone hdense

namespace Example

local instance : MeasurableSpace E := borel _
local instance : BorelSpace E := ⟨rfl⟩
local instance : MeasurableSpace (Lp ℝ ∞ μ) := borel _
local instance : BorelSpace (Lp ℝ ∞ μ) := ⟨rfl⟩

theorem example_interior (P : Pairing) : (exFamily P).J =
    interior ((exFamily P).G '' (exFamily P).B) := by
  change Ioo (-1) 1 = interior (Gamma P '' B)
  rw [all_levels,interior_Ico]

/-- Concrete full answer to both old questions for the actual Lebesgue
    bounded-density domain. Only the classical integral duality and Vitali
    theorem are supplied as external mathematical inputs. -/
theorem counterexample (P : Pairing) (hv : VitaliInterval) :
    Gamma P '' B = Ico (-1) 1 ∧
    ContinuousOn (Gamma P) B ∧
    (∀ r : ℝ, Convex ℝ {f ∈ B | Gamma P f = r}) ∧
    (∀ f ∈ B, Gamma P f ∈ Ioo (-1) 1 → ∀ ε > 0,
      ∃ fminus ∈ B, ∃ fplus ∈ B,
        Gamma P fminus < Gamma P f ∧ Gamma P f < Gamma P fplus ∧
        (∀ᵐ x ∂μ, ‖fminus x - f x‖ ≤ ε) ∧ (∀ᵐ x ∂μ, ‖fplus x - f x‖ ≤ ε)) ∧
    MeasurableSet {f ∈ B | Gamma P f ∈ Ioo (-1) 1} ∧
    (∀ r ∈ Ioo (-1) 1, ‖DZ P r‖ = 1 ∧
      ∀ f ∈ B, (0 < DZ P r f ↔ r < Gamma P f) ∧
        (DZ P r f < 0 ↔ Gamma P f < r) ∧ (DZ P r f = 0 ↔ Gamma P f = r)) ∧
    (∀ r ∈ Ioo (-1) 1, ∀ w : E →L[ℝ] ℝ,
      ‖w‖ = 1 → (∀ f ∈ B, Gamma P f = r → w f = 0) →
      w left < 0 → w = DZ P r) ∧
    (¬ NullMeasurable Z (volume.restrict (Ioo (-1) 1))) ∧
    (¬ AEStronglyMeasurable Z (volume.restrict (Ioo (-1) 1))) ∧
    (¬ (exFamily P).AllG5) ∧
    (∀ f : E, Tendsto (fun n => DZ P (seq n) f) atTop (𝓝 (DZ P 0 f / 2))) ∧
    Measurable (fun z : ℝ×ℝ => ‖H z.1‖⁻¹ * h z.1 z.2) := by
  have hspan := density_levelSpan μ 1 (exFamily P) rfl (example_interior P)
  have hdense := span_dense μ 1 ENNReal.one_ne_top
  refine ⟨all_levels P,Gamma_cont P,convex_level P,
    fun f hf hr ε hε => G2 P hf hr ε hε,G4 P,?_,?_,
    not_norm_nullMeasurable hv,not_bochner hv,?_,half_limit P,joint_rep_measurable⟩
  · intro r hr
    let D := exFamily P
    exact ⟨D.normOne r hr,fun f hf =>
      ⟨D.pos r hr f hf,D.neg r hr f hf,(level_zero_iff μ 1 D r hr f hf).symm⟩⟩
  · intro r hr w hw hzero hneg
    exact normalized_unique P hspan hdense r hr w hw hzero hneg
  · intro h
    exact literal_G5_fails P hspan hdense (unit_distance E)
      (h 0 ⟨by norm_num,by norm_num⟩ seq
        (fun n => ⟨by linarith [seq_pos n],by linarith [seq_small n]⟩) seq_lim)

end Example

#print axioms anchored_regularity
#print axioms norm_borel_companion
#print axioms finite_p_regularity
#print axioms endpoint_regular
#print axioms Example.counterexample
#print axioms density_levelSpan
#print axioms unit_distance
#print axioms includeLp_norm
#print axioms includeLp_inj
#print axioms include_density
#print axioms B1
#print axioms linf_inj
#print axioms linf_dominates
#print axioms tangent_exact
#print axioms B2star_ball
#print axioms linf_bound
#print axioms Example.auxiliary_scope

end
end Steinwart
