import Family
import Fourier
import Mathlib.Analysis.Complex.Tietze
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
open Filter Topology Set NormedSpace TopologicalSpace MeasureTheory
namespace Helson
noncomputable section
lemma helson_subset {E F : Set ℂ} (hE : isHelson E) (hF : IsClosed F) (hsub : F⊆E) : isHelson F := by
  refine ⟨hE.1.of_isClosed_subset hF hsub,hsub.trans hE.2.1,fun f hf=>?_⟩
  obtain ⟨g,hg⟩ := ContinuousMap.exists_restrict_eq hF ⟨f,hf⟩
  obtain ⟨a,ha⟩ := hE.2.2 (fun z : E=>g z.val) (g.continuous.comp continuous_subtype_val)
  exact ⟨a,fun z=> (ha ⟨z.val,hsub z.property⟩).trans (congrArg (fun w : C(F,ℂ)=>w z) hg)⟩
def circleNull (F : Set ℂ) : Prop := volume (Icc (0:ℝ) (2*Real.pi) ∩ (fun t : ℝ => Complex.exp ((t:ℂ)*Complex.I)) ⁻¹' F)=0
def HelsonNull : Prop := ∀ E : Set ℂ, isHelson E → circleNull E
-- Körner's pseudofunction, written as the reflected Fourier coefficient sequence; support = annihilator of local zeros.
def Korner : Prop := ∃ E : Set ℂ, isHelson E ∧ ∃ g : C0, g≠0 ∧ g∈suppSpace E
lemma finite_weak_to_norm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X] (x : ℤ→X)
    (hb : ∃ C : ℝ, ∀ n, ‖x n‖≤C) (h : ∀ F : X →L[ℂ] ℂ, Tendsto (fun n=>F (x n)) cofinite (𝓝 0)) : Tendsto x cofinite (𝓝 0) := by
  letI : ProperSpace X := FiniteDimensional.proper ℂ X
  obtain ⟨C,hC⟩ := hb
  have K : IsCompact (Metric.closedBall (0:X) C) := isCompact_closedBall _ _
  apply K.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall fun n=> by simpa only [Metric.mem_closedBall,dist_zero_right] using hC n)
  intro y _ hcl
  by_contra hn
  obtain ⟨F,hF⟩ := SeparatingDual.exists_separating_of_ne (R:=ℂ) hn
  have H := hcl.tendsto_comp (F.continuous.tendsto y)
  have H' : MapClusterPt (F y) cofinite (fun n=>F (x n)) := H
  change (𝓝 (F y) ⊓ Filter.map (fun n=>F (x n)) cofinite).NeBot at H'
  letI := H'
  have h₁ : Tendsto id (𝓝 (F y) ⊓ Filter.map (fun n=>F (x n)) cofinite) (𝓝 (F y)) := tendsto_id.mono_left inf_le_left
  have h₂ : Tendsto id (𝓝 (F y) ⊓ Filter.map (fun n=>F (x n)) cofinite) (𝓝 0) := (show Tendsto id (Filter.map (fun n=>F (x n)) cofinite) (𝓝 0) from by change Filter.map (fun n=>F (x n)) cofinite ≤ 𝓝 0; exact h F).mono_left inf_le_right
  exact hF ((tendsto_nhds_unique h₁ h₂).trans (map_zero F).symm)
lemma no_finite {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (x : ℤ→X)
    (hb : ∃ C : ℝ, ∀ n, ‖x n‖≤C) (h : ∀ F : X →L[ℂ] ℂ, Tendsto (fun n=>F (x n)) cofinite (𝓝 0))
    {c : ℝ} (hc : 0<c) (hl : ∀ n, c≤‖x n‖) : ¬FiniteDimensional ℂ X := by
  intro hfin
  letI := hfin
  have H := (continuous_norm.tendsto (0:X)).comp (finite_weak_to_norm x hb h)
  have H' : Tendsto (fun n=>‖x n‖) cofinite (𝓝 0) := by simpa only [Function.comp_def,norm_zero] using H
  exact hc.not_ge (le_of_tendsto_of_tendsto' tendsto_const_nhds H' hl)
end
end Helson
