import Split
import Segments
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
open MeasureTheory Set Filter LeadersScalar
open scoped ENNReal
namespace ZR
noncomputable section
def typeU : Measure (Fin 3) := (1/3:ℝ≥0∞) • Measure.count
def radU : Measure ℝ := (4:ℝ≥0∞) • volume.restrict (Ioc 0 (1/4))
instance : IsProbabilityMeasure typeU := ⟨by
  norm_num [typeU,Measure.smul_apply,Measure.count_univ]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
instance : IsProbabilityMeasure radU := ⟨by
  norm_num [radU,Measure.smul_apply,Real.volume_Ioc]
  rw [←ENNReal.ofReal_ofNat 4,←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4)]
  norm_num⟩
instance : NullSingletonClass radU := ⟨fun x=>by simp [radU,Measure.smul_apply]⟩
def typeLaw : Measure (Fin 3×ℝ) := typeU.prod radU
instance : IsProbabilityMeasure typeLaw := by unfold typeLaw; infer_instance
instance : NullSingletonClass typeLaw := by unfold typeLaw; infer_instance
lemma typeMass (i : Fin 3) : typeU {i}=1/3 := by simp [typeU,Measure.smul_apply]
lemma typeMassReal (i : Fin 3) : typeU.real {i}=1/3 := by rw [Measure.real,typeMass]; norm_num
lemma radU_ae : ∀ᵐ r ∂radU,r ∈ Ioc (0:ℝ) (1/4) := by
  rw [ae_iff]
  change radU (Ioc (0:ℝ) (1/4))ᶜ=0
  rw [radU,Measure.smul_apply,Measure.restrict_apply measurableSet_Ioc.compl,Set.compl_inter_self,measure_empty,smul_zero]
lemma typeLaw_ae : ∀ᵐ z ∂typeLaw,z.2∈Ioc (0:ℝ) (1/4) := measurePreserving_snd.quasiMeasurePreserving.ae radU_ae
lemma type_perm_mp (σ : Equiv.Perm (Fin 3)) : MeasurePreserving σ typeU typeU := by
  have hm : Measurable σ := measurable_of_countable _
  refine ⟨hm,Measure.ext_of_singleton fun i=>?_⟩
  rw [Measure.map_apply hm (measurableSet_singleton i),show σ ⁻¹' {i}={σ.symm i} by ext j; change σ j=i ↔ j=σ.symm i; exact σ.eq_symm_apply.symm, typeMass,typeMass]
def point (z : Fin 3×ℝ) : ℝ×ℝ := if z.1=0 then LeadersScalar.A z.2 else if z.1=1 then LeadersScalar.B z.2 else LeadersScalar.C z.2
lemma point_meas : Measurable point := by
  unfold point LeadersScalar.A LeadersScalar.B LeadersScalar.C
  exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) (by fun_prop)
    (Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) (by fun_prop) (by fun_prop))
def segLaw : Measure (ℝ×ℝ) := typeLaw.map point
instance : IsProbabilityMeasure segLaw := Measure.isProbabilityMeasure_map point_meas.aemeasurable
lemma point_mp : MeasurePreserving point typeLaw segLaw := ⟨point_meas,rfl⟩
end
end ZR
