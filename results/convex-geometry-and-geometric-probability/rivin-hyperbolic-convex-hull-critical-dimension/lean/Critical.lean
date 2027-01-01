import Euclid

namespace RH
open MeasureTheory Set
open scoped ENNReal NNReal

theorem F_critical_zero {m:ℕ} (D:Family m) (hm:0<m) :
    Measure.hausdorffMeasure (m:ℝ) (Fset D)=0 := by
  have hm0 : 0<(m:ℝ) := by positivity
  letI := Measure.nullSingletonClass_hausdorff (V m) hm0
  have hA:= (anchor_finite m).countable.measure_zero (Measure.hausdorffMeasure (m:ℝ))
  have hK: (Measure.hausdorffMeasure (m:ℝ)) (⋃ n,D.K n)=0:=
    measure_iUnion_null (fun n=>(D.dimension n).2 _ (dimVal_lt hm n))
  unfold Fset
  exact nonpos_iff_eq_zero.mp ((measure_union_le _ _).trans (by rw [hA,hK,zero_add]))

theorem finiteIdeal_critical_zero {m:ℕ} (D:Family m) (hm:0<m) :
    Measure.hausdorffMeasure (m:ℝ) (finiteIdeal (Fset D))=0:=by
  have hm0 : 0<(m:ℝ) := by positivity
  have HH:Measure.hausdorffMeasure (m:ℝ) (base '' Fset D)=0:=by
    rw [(isometry_base m).hausdorffMeasure_image (Or.inl hm0.le),F_critical_zero D hm]
  letI:=Measure.nullSingletonClass_hausdorff (X m) hm0
  have H:Measure.hausdorffMeasure (m:ℝ) (Set.range (normal (m:=m)))=0:=
    (Set.finite_range _).countable.measure_zero _
  unfold finiteIdeal
  exact nonpos_iff_eq_zero.mp ((measure_union_le _ _).trans (by rw [HH,H,zero_add]))

theorem idealSet_critical_zero {m:ℕ} (D:Family m) (hm:0<m) :
    Measure.hausdorffMeasure (m:ℝ) (idealSet D)=0:=by
  have hm0 : 0<(m:ℝ) := by positivity
  have H:=(stereo_lipschitzOn _ (finiteIdeal_in_box D)).hausdorffMeasure_image_le hm0.le
  rw [finiteIdeal_critical_zero D hm,mul_zero] at H
  letI:=Measure.nullSingletonClass_hausdorff (RH.H m) hm0
  unfold idealSet
  rw [←singleton_union]
  apply nonpos_iff_eq_zero.mp
  apply (measure_union_le _ _).trans
  rw [measure_singleton,nonpos_iff_eq_zero.mp H,zero_add]

theorem euclidIdeal_critical_zero {m:ℕ} (D:Family m) (hm:0<m) :
    Measure.hausdorffMeasure (m:ℝ) (euclidIdeal D)=0:=by
  have H:=(flat_lipschitz m).lipschitzOnWith.hausdorffMeasure_image_le
    (by positivity : 0≤(m:ℝ)) (s:=idealSet D)
  rw [idealSet_critical_zero D hm,mul_zero] at H
  exact nonpos_iff_eq_zero.mp H
end RH
