import Base
import Multiply
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.Compact.Basic
open Set Filter Topology MeasureTheory
open scoped ENNReal
noncomputable section
namespace Stroethoff
/-- Normalized planar Lebesgue area on the actual open unit disk. -/
def area : Measure ℂ := (((ENNReal.ofReal Real.pi)⁻¹) • (volume:Measure ℂ)).restrict D
lemma area_univ : area univ=1 := by
  rw [area,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,Measure.smul_apply]
  have h : (volume:Measure ℂ) D=ENNReal.ofReal Real.pi := by
    simp [D,Complex.volume_ball, ← NNReal.coe_real_pi]
  rw [h,smul_eq_mul,ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top]
lemma ae_D : ∀ᵐ z ∂area, z∈D := ae_restrict_mem D_open.measurableSet
abbrev Ambient := Lp ℂ 2 area
/-- Analytic square-integrable functions, as genuine equivalence classes in L². -/
def IsBergman (f:Ambient) : Prop := ∃ H:ℂ→ℂ, AnalyticOnNhd ℂ H D ∧ ⇑f =ᵐ[area] H
def Bspace : Submodule ℂ Ambient where
  carrier := {f | IsBergman f}
  zero_mem' := ⟨0,analyticOnNhd_const (v:=(0:ℂ)),Lp.coeFn_zero ℂ 2 area⟩
  add_mem' := by
    rintro f g ⟨F,hF,hf⟩ ⟨G,hG,hg⟩
    refine ⟨F+G,hF.add hG,?_⟩
    exact (Lp.coeFn_add f g).trans (hf.add hg)
  smul_mem' := by
    rintro c f ⟨F,hF,hf⟩
    refine ⟨c • F,hF.const_smul,?_⟩
    exact (Lp.coeFn_smul c f).trans (hf.const_smul c)
abbrev Bergman := ↥Bspace
/-- Classical closedness of the Bergman subspace, Stroethoff (1993) p.1080,
and (1997) Example 1.6, p.363. -/
def BergmanClosedInput : Prop := IsClosed (Bspace:Set Ambient)
lemma bergman_complete (h:BergmanClosedInput) : CompleteSpace Bergman :=
  h.isComplete.completeSpace_coe
lemma aesm_area {F:ℂ→ℂ} (h:ContinuousOn F D) : AEStronglyMeasurable F area :=
  h.aestronglyMeasurable D_open.measurableSet
lemma aebd_area {F:ℂ→ℂ} (h:∃ C:ℝ,∀ z∈D, ‖F z‖≤C) : ∃ C:ℝ, ∀ᵐ z ∂area, ‖F z‖≤C := by
  obtain ⟨C,hC⟩:=h
  exact ⟨C,ae_D.mono fun z hz=>hC z hz⟩
lemma multiplier_exists (F:ℂ→ℂ) (h:ContinuousOn F D) (hb:∃ C:ℝ,∀ z∈D, ‖F z‖≤C) :
    ∃ T:Ambient→L[ℂ] Ambient,∀ f:Ambient,⇑(T f)=ᵐ[area] fun z=>F z*f z := by
  obtain ⟨C,hC⟩:=aebd_area hb
  exact exists_multiplyLp (aesm_area h) hC
def multiplier (F:ℂ→ℂ) (h:ContinuousOn F D) (hb:∃ C:ℝ,∀ z∈D, ‖F z‖≤C) :
    Ambient→L[ℂ] Ambient := Classical.choose (multiplier_exists F h hb)
lemma multiplier_spec (F:ℂ→ℂ) (h:ContinuousOn F D) (hb:∃ C:ℝ,∀ z∈D, ‖F z‖≤C)
    (f:Ambient) : ⇑(multiplier F h hb f)=ᵐ[area] fun z=>F z*f z :=
  Classical.choose_spec (multiplier_exists F h hb) f
def toeplitz (hB:BergmanClosedInput) (F:ℂ→ℂ) (h:ContinuousOn F D) (hb:∃ C:ℝ,∀ z∈D, ‖F z‖≤C) :
    Bergman→L[ℂ] Bergman :=
  letI : CompleteSpace Bergman := bergman_complete hB
  Bspace.orthogonalProjectionOnto.comp ((multiplier F h hb).comp Bspace.subtypeL)
end Stroethoff
