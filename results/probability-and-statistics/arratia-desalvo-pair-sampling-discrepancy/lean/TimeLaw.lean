import Mathlib.Tactic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology
namespace PairSampling

structure TimeLaw where
  μ : Measure ℝ
  prob : μ univ=1
  positive : μ (Ioi 0)=1
  atomless : ∀ t:ℝ, μ {t}=0

instance (U:TimeLaw) : IsProbabilityMeasure U.μ := ⟨U.prob⟩
def surv (U:TimeLaw) (t:ℝ) : ℝ := U.μ.real (Ioi t)
lemma surv_nonneg (U:TimeLaw) (t:ℝ) : 0≤surv U t:=ENNReal.toReal_nonneg
lemma surv_le_one (U:TimeLaw) (t:ℝ) : surv U t≤1 := by
  have H := measureReal_mono (μ:=U.μ) (subset_univ (Ioi t))
  simpa [surv,measureReal_def,U.prob] using H
lemma surv_anti (U:TimeLaw) : Antitone (surv U) := fun _ _ h=>measureReal_mono (Ioi_subset_Ioi h)
lemma surv_measurable (U:TimeLaw) : Measurable (surv U) := (surv_anti U).measurable
lemma surv_integrable (U V:TimeLaw) : Integrable (surv V) U.μ := by
  apply (integrable_const (1:ℝ)).mono' (surv_measurable V).aestronglyMeasurable
  exact Eventually.of_forall (fun t=>by rw [Real.norm_eq_abs,abs_of_nonneg (surv_nonneg V t)]; exact surv_le_one V t)
lemma time_positive_ae (U:TimeLaw) : ∀ᵐ t∂U.μ,0<t := by
  have H := measure_compl (μ:=U.μ) (measurableSet_Ioi (a:=0)) (measure_ne_top U.μ _)
  rw [U.positive,U.prob,tsub_self] at H
  exact H

def race (U V:TimeLaw) : ℝ := ∫ t,surv V t ∂U.μ
lemma race_nonneg (U V:TimeLaw) : 0≤race U V:=integral_nonneg (surv_nonneg V)
lemma race_le_one (U V:TimeLaw) : race U V≤1 := by
  have H := integral_mono (surv_integrable U V) (integrable_const (1:ℝ)) (surv_le_one V)
  simpa [race,integral_const,measureReal_def,U.prob] using H
lemma race_second_le (U V W:TimeLaw) (h:∀ t:ℝ,0<t → surv V t≤surv W t) : race U V≤race U W :=
  integral_mono_ae (surv_integrable U V) (surv_integrable U W) ((time_positive_ae U).mono h)
lemma race_second_lt (U V W:TimeLaw) (h:∀ t:ℝ,0<t → surv V t<surv W t) : race U V<race U W := by
  have hdiff : Integrable (fun t=>surv W t-surv V t) U.μ := (surv_integrable U W).sub (surv_integrable U V)
  have hpos : 0≤ᵐ[U.μ] (fun t=>surv W t-surv V t) := (time_positive_ae U).mono (fun t ht=>sub_nonneg.mpr (h t ht).le)
  have hn : U.μ (Function.support (fun t=>surv W t-surv V t))≠0 := by
    have H := measure_mono (μ:=U.μ) (show Ioi (0:ℝ)⊆Function.support (fun t=>surv W t-surv V t) from fun t ht=>(sub_pos.mpr (h t ht)).ne')
    rw [U.positive] at H
    exact ne_of_gt (zero_lt_one.trans_le H)
  have H := (integral_pos_iff_support_of_nonneg_ae hpos hdiff).mpr (pos_iff_ne_zero.mpr hn)
  rw [integral_sub (surv_integrable U W) (surv_integrable U V)] at H
  exact sub_pos.mp H

-- Complementarity is a generic independent atomless-time identity. Prove
-- directly by integrating the indicator on the product measure both ways.
lemma race_complement (U V:TimeLaw) : race U V+race V U=1 := by
  let f : ℝ→ℝ→ℝ := fun x y=>if x<y then 1 else 0
  let T : Set (ℝ×ℝ) := {z|z.1<z.2}
  have hT:MeasurableSet T:=measurableSet_lt measurable_fst measurable_snd
  have hf : Integrable (Function.uncurry f) (U.μ.prod V.μ) := by
    have he:Function.uncurry f=T.indicator (fun _=>1):=by
      funext z; by_cases h:z.1<z.2 <;> simp [Function.uncurry,f,T,h]
    rw [he]; exact (integrable_const (1:ℝ)).indicator hT
  have hV (x:ℝ) : (∫ y,f x y ∂V.μ)=surv V x := by
    have he:(f x)=(Ioi x).indicator (fun _=>1):=by funext y; by_cases h:x<y <;> simp [f,h]
    rw [he,integral_indicator measurableSet_Ioi,integral_const,measureReal_restrict_apply_univ,smul_eq_mul,mul_one]; rfl
  have hU (y:ℝ) : (∫ x,f x y ∂U.μ)=1-surv U y := by
    have he:(fun x=>f x y)=(Iio y).indicator (fun _=>1):=by funext x; by_cases h:x<y <;> simp [f,h]
    rw [he,integral_indicator measurableSet_Iio,integral_const,measureReal_restrict_apply_univ,smul_eq_mul,mul_one]
    have he' : Iic y=Iio y∪{y}:=by ext x; simp only [mem_Iic,mem_union,mem_Iio,mem_singleton_iff]; exact le_iff_lt_or_eq
    have hdis : Disjoint (Iio y) {y}:=by simp
    have H : U.μ (Iic y)=U.μ (Iio y) := by rw [he',measure_union hdis (measurableSet_singleton y),U.atomless,add_zero]
    have H' : U.μ.real (Iic y)=U.μ.real (Iio y) := congrArg ENNReal.toReal H
    rw [←H',←compl_Ioi,measureReal_compl measurableSet_Ioi]
    simp [surv,measureReal_def,U.prob]
  have H:=integral_integral_swap hf
  simp_rw [hV,hU] at H
  rw [integral_sub (integrable_const (1:ℝ)) (surv_integrable V U),integral_const] at H
  simp [measureReal_def,V.prob] at H
  unfold race; linarith
end PairSampling
