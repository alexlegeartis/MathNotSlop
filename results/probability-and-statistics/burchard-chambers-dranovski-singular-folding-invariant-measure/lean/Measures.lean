import Geometry
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Haar.Unique

noncomputable section
open Set Function MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal
namespace BCD

abbrev σ : Measure C := volume

def P (b : C) (p q : ℝ≥0) (μ : Measure C) : Measure C :=
  p • μ.map (Fpos b) + q • μ.map (Fneg b)

def K (b : C) (p q a d : ℝ≥0) (μ : Measure C) : Measure C :=
  a • P 0 p q μ + d • P b (1/2) (1/2) μ

instance finite_P (b : C) (p q : ℝ≥0) (μ : Measure C) [IsFiniteMeasure μ] :
    IsFiniteMeasure (P b p q μ) := by
  letI := μ.isFiniteMeasure_map (Fpos b)
  letI := μ.isFiniteMeasure_map (Fneg b)
  unfold P; infer_instance
instance finite_K (b : C) (p q a d : ℝ≥0) (μ : Measure C) [IsFiniteMeasure μ] :
    IsFiniteMeasure (K b p q a d μ) := by unfold K; infer_instance

theorem R_meas (b : C) : Measurable (R b) := (R_continuous b).measurable

theorem R_preserving (b : C) : MeasurePreserving (R b) σ σ := by
  change MeasurePreserving (fun x : C => b+b-x) σ σ
  simp_rw [sub_eq_add_neg]
  exact (measurePreserving_add_left σ (b+b)).comp (measurePreserving_neg σ)

theorem R_embedding (b : C) : MeasurableEmbedding (R b) := by
  let e : C ≃ₜ C :=
    { toEquiv := ⟨R b,R b,R_invol b,R_invol b⟩
      continuous_toFun := R_continuous b
      continuous_invFun := R_continuous b }
  exact e.measurableEmbedding

theorem map_fold_sum (b : C) (μ : Measure C) :
    μ.map (Fpos b) + μ.map (Fneg b) = μ + μ.map (R b) := by
  ext A hA
  simp only [Measure.add_apply, Measure.map_apply (fp_meas b) hA,
    Measure.map_apply (fn_meas b) hA, Measure.map_apply (R_meas b) hA]
  have hu : Fpos b ⁻¹' A ∪ Fneg b ⁻¹' A = A ∪ R b ⁻¹' A := by
    ext x; simp only [mem_union,mem_preimage]
    rcases fold_pairs b x with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [h₁,h₂] <;> tauto
  have hi : Fpos b ⁻¹' A ∩ Fneg b ⁻¹' A = A ∩ R b ⁻¹' A := by
    ext x; simp only [mem_inter_iff,mem_preimage]
    rcases fold_pairs b x with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [h₁,h₂] <;> tauto
  rw [← measure_union_add_inter _ (fn_meas b hA),
      ← measure_union_add_inter _ (R_meas b hA),hu,hi]

theorem balanced (b : C) (μ : Measure C) :
    P b (1/2) (1/2) μ = (1/2 : ℝ≥0) • (μ + μ.map (R b)) := by
  unfold P; rw [← smul_add, map_fold_sum]

theorem P_mass (b : C) (p q : ℝ≥0) (h : p+q=1) (μ : Measure C) : P b p q μ univ = μ univ := by
  simp only [P, Measure.add_apply, Measure.smul_apply, Measure.map_apply (fp_meas b) MeasurableSet.univ,
    Measure.map_apply (fn_meas b) MeasurableSet.univ, Set.preimage_univ]
  rw [← add_smul,h,one_smul]

theorem uniform_balanced (b : C) (a d : ℝ≥0) (h : a+d=1) : K b (1/2) (1/2) a d σ = σ := by
  have eq (b : C) : P b (1/2) (1/2) σ = σ := by
    rw [balanced, (R_preserving b).map_eq,smul_add, ← add_smul]
    norm_num
  rw [K,eq,eq,← add_smul,h,one_smul]
end BCD
