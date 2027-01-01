import Approx
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
open Set Finset Filter MeasureTheory Topology ENNReal
noncomputable section
namespace RS
variable {Ω : Type*} [m : MeasurableSpace Ω]

/-- A real, pointwise [0,1]-bounded representative of the RN derivative of a dominated finite measure. -/
theorem density01 {η ν : Measure Ω} [IsFiniteMeasure η] (hν : ν≤η) :
    ∃ d : RV Ω, Measurable d ∧ (∀ w,0≤d w ∧ d w≤1) ∧
      ∀ g : RV Ω, ex ν g=ex η (fun w=>d w*g w) := by
  letI : IsFiniteMeasure ν := isFiniteMeasure_of_le η hν
  letI : ν.HaveLebesgueDecomposition η := Measure.haveLebesgueDecomposition_of_finiteMeasure
  have H := Measure.haveLebesgueDecomposition_add ν η
  rw [Measure.singularPart_eq_zero_of_ac (Measure.absolutelyContinuous_of_le hν),zero_add] at H
  let r := ν.rnDeriv η
  have hr : Measurable r := Measure.measurable_rnDeriv _ _
  have hle : r≤ᵐ[η] (1 : Ω→ℝ≥0∞) := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hr fun s hs _=>?_
    rw [←withDensity_apply _ hs,show η.withDensity r=ν from H.symm]
    simpa only [Pi.one_apply,setLIntegral_one] using hν s
  let d : RV Ω := fun w=>(min (r w) 1).toReal
  have hd : Measurable d := (hr.min measurable_const).ennreal_toReal
  have hb (w : Ω) : 0≤d w ∧ d w≤1 := by
    refine ⟨ENNReal.toReal_nonneg,?_⟩
    exact (ENNReal.toReal_le_toReal (ne_of_lt ((min_le_right _ _).trans_lt ENNReal.one_lt_top)) ENNReal.one_ne_top).2 (min_le_right _ _)
  have he : (fun w=>ENNReal.ofReal (d w))=ᵐ[η] r := by
    filter_upwards [hle] with w hw
    have H' : r w≤1 := hw
    simp [d,min_eq_left H',ENNReal.ofReal_toReal (ne_of_lt (H'.trans_lt ENNReal.one_lt_top))]
  have hh : η.withDensity (fun w=>ENNReal.ofReal (d w))=ν :=
    (withDensity_congr_ae he).trans H.symm
  refine ⟨d,hd,hb,fun g=>?_⟩
  have E := integral_withDensity_eq_integral_toReal_smul (μ:=η) hd.ennreal_ofReal
    (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top) g
  rw [hh] at E
  simpa only [ex,ENNReal.toReal_ofReal (hb _).1,smul_eq_mul] using E

/-- Bounded conditional expectation by the finite-measure Radon–Nikodym theorem on the sub-sigma field. -/
theorem boundedCE (μ : Measure Ω) [IsFiniteMeasure μ] : BoundedCE μ := by
  intro F hF f L hf hL hfb
  by_cases h0 : L=0
  · have H : f=0 := by
      funext w
      exact abs_eq_zero.mp (le_antisymm (h0 ▸ hfb w) (abs_nonneg _))
    exact ⟨0,measurable_const,fun w=>by simp [hL],by simp [H,CondZero,ex]⟩
  have hLp : 0<L := lt_of_le_of_ne hL (Ne.symm h0)
  let u : RV Ω := fun w=>(f w+L)/(2*L)
  have hu : Measurable[m] u := (hf.add measurable_const).div_const _
  have hub (w : Ω) : 0≤u w ∧ u w≤1 := by
    have hh := abs_le.mp (hfb w)
    exact ⟨div_nonneg (by linarith) (by positivity),(div_le_one (by positivity)).2 (by linarith)⟩
  let ν := μ.withDensity (fun w=>ENNReal.ofReal (u w))
  have hν : ν≤μ := by
    rw [←withDensity_one (μ:=μ)]
    exact withDensity_mono (Eventually.of_forall fun w=>ENNReal.ofReal_le_one.2 (hub w).2)
  letI : IsFiniteMeasure ν := isFiniteMeasure_of_le μ hν
  have htrim : ν.trim hF≤μ.trim hF := by
    apply @Measure.le_iff Ω F _ _ |>.2
    intro s hs
    rw [trim_measurableSet_eq hF hs,trim_measurableSet_eq hF hs]
    exact hν s
  obtain ⟨d,hd,hdb,hEqu⟩ := @density01 Ω F (μ.trim hF) (ν.trim hF) inferInstance htrim
  let c : RV Ω := fun w=>2*L*d w-L
  have hc : Measurable[F] c := (measurable_const.mul hd).sub measurable_const
  have hcb (w : Ω) : |c w|≤L := by
    have hh := hdb w
    apply abs_le.mpr
    dsimp [c]
    constructor <;> nlinarith
  refine ⟨c,hc,hcb,?_⟩
  intro g hg ⟨K,hK⟩
  letI : MeasurableSpace Ω := m
  have H1 : @ex Ω m ν g=@ex Ω F (ν.trim hF) g := integral_trim hF hg.stronglyMeasurable
  have H2 : @ex Ω m μ (fun w=>d w*g w)=@ex Ω F (μ.trim hF) (fun w=>d w*g w) :=
    integral_trim hF (hd.mul hg).stronglyMeasurable
  have H3 : @ex Ω m ν g=@ex Ω m μ (fun w=>u w*g w) := by
    have E := integral_withDensity_eq_integral_toReal_smul (μ:=μ) hu.ennreal_ofReal
      (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top) g
    simpa only [ν,ex,ENNReal.toReal_ofReal (hub _).1,smul_eq_mul] using E
  have HE : @ex Ω m μ (fun w=>u w*g w)=@ex Ω m μ (fun w=>d w*g w) := by
    rw [←H3,H1,hEqu g,←H2]
  have hgm : Measurable[m] g := hg.mono hF le_rfl
  have hui : Integrable u μ := integrable_bounded hu (Eventually.of_forall fun w=>by rw [abs_of_nonneg (hub w).1]; exact (hub w).2)
  have hdi : Integrable d μ := integrable_bounded (hd.mono hF le_rfl)
    (Eventually.of_forall fun w=>by rw [abs_of_nonneg (hdb w).1]; exact (hdb w).2)
  rw [show (fun w=>(f w-c w)*g w)=(fun w=>2*L*(u w*g w-d w*g w)) by
    funext w; dsimp [c,u]; field_simp [h0] <;> ring,
    ex_scale,ex_sub (integrable_test hui hgm hK) (integrable_test hdi hgm hK),HE,sub_self,mul_zero]
end RS
