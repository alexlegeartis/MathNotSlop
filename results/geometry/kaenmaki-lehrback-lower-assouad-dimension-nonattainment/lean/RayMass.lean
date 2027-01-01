import RayDimensions
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
namespace LowerAssouad
open Set MeasureTheory
noncomputable section

instance : MeasurableSpace Ray := borel Ray
instance : BorelSpace Ray := ⟨rfl⟩

def rayFullSupport (μ : Measure Ray) : Prop :=
  ∀ x : Ray, ∀ r>0, 0<μ.real (Metric.ball x r)

def rayRegExp (μ : Measure Ray) (t : ℝ) : Prop :=
  0≤t ∧ ∃ C≥1, ∀ (x : Ray) (r R : ℝ), 0<r → r<R → R<1 →
    μ.real (Metric.closedBall x r)≤C*(r/R)^t*μ.real (Metric.closedBall x R)

def rayRegDim (μ : Measure Ray) : ℝ := sSup {t : ℝ | rayRegExp μ t}

def pushMeasure (μ : Measure Ray) : Measure F := μ.map encode

instance (μ : Measure Ray) [IsFiniteMeasure μ] : IsFiniteMeasure (pushMeasure μ) :=
  μ.isFiniteMeasure_map encode

theorem push_real (μ : Measure Ray) {s : Set F} (hs : MeasurableSet s) :
    (pushMeasure μ).real s=μ.real (encode ⁻¹' s) :=
  map_measureReal_apply encode_lip.continuous.measurable hs

theorem ray_support_push (μ : Measure Ray) [IsFiniteMeasure μ] (hs : rayFullSupport μ) :
    FullSupport (pushMeasure μ) := by
  intro x r hr
  have H := hs (decode x) r hr
  rw [push_real μ Metric.isOpen_ball.measurableSet]
  apply H.trans_le
  apply measureReal_mono (h₂ := measure_ne_top μ _)
  intro y hy
  have H' := (biLip y (decode x)).2
  rw [encode_decode] at H'
  exact Metric.mem_ball.mpr (H'.trans_lt (Metric.mem_ball.mp hy))

theorem push_support_ray (μ : Measure Ray) [IsFiniteMeasure μ] (hs : FullSupport (pushMeasure μ)) :
    rayFullSupport μ := by
  intro x r hr
  have H := hs (encode x) (r/5) (by linarith)
  rw [push_real μ Metric.isOpen_ball.measurableSet] at H
  apply H.trans_le
  apply measureReal_mono (h₂ := measure_ne_top μ _)
  intro y hy
  have H' := (biLip y x).1
  have hy' : dist (encode y) (encode x)<r/5 := Metric.mem_ball.mp hy
  exact Metric.mem_ball.mpr (by linarith)

theorem scaled_rpow_ge_one {t r R : ℝ} (ht : 0≤t) (hr : 0<r) (hR : 0<R)
    (h : R≤5*r) : 1≤(5:ℝ)^t*(r/R)^t := by
  rw [← Real.mul_rpow (by norm_num) (by positivity)]
  apply Real.one_le_rpow _ ht
  rw [←mul_div_assoc]
  exact (le_div_iff₀ hR).mpr (by simpa using h)

/-- Transfer an admissible lower exponent from the actual ray metric to F. -/
theorem rayReg_to_F (μ : Measure Ray) [IsFiniteMeasure μ] {t : ℝ} (ht : rayRegExp μ t) :
    regExp (pushMeasure μ) t := by
  rcases ht with ⟨ht,C,hC,H⟩
  have h5 : 1≤(5:ℝ)^t := Real.one_le_rpow (by norm_num) ht
  refine ⟨ht,C*(5:ℝ)^t,by nlinarith,?_⟩
  intro x r R hr hrr hR
  have hR0 := hr.trans hrr
  have hratio0 : 0≤r/R := div_nonneg hr.le hR0.le
  have hcoef : 0≤C*(5:ℝ)^t*(r/R)^t := by positivity
  by_cases hsmall : 5*r<R
  · have hR1 : R<1 := hR.trans_le F_diam_upper
    have hinner : encode ⁻¹' Metric.closedBall x r⊆Metric.closedBall (decode x) (5*r) := by
      intro y hy
      have HH := (biLip y (decode x)).1
      rw [encode_decode] at HH
      have hy' : dist (encode y) x≤r := Metric.mem_closedBall.mp hy
      exact Metric.mem_closedBall.mpr (by linarith)
    have houter : Metric.closedBall (decode x) R⊆encode ⁻¹' Metric.closedBall x R := by
      intro y hy
      have HH := (biLip y (decode x)).2
      rw [encode_decode] at HH
      exact Metric.mem_closedBall.mpr (HH.trans (Metric.mem_closedBall.mp hy))
    have HH := H (decode x) (5*r) R (by linarith) hsmall hR1
    rw [show 5*r/R=5*(r/R) by ring,Real.mul_rpow (by norm_num) hratio0] at HH
    rw [←mul_assoc] at HH
    rw [push_real μ Metric.isClosed_closedBall.measurableSet,push_real μ Metric.isClosed_closedBall.measurableSet]
    exact (measureReal_mono hinner).trans (HH.trans (mul_le_mul_of_nonneg_left (measureReal_mono houter) hcoef))
  · have hcoef' : 1≤C*(5:ℝ)^t*(r/R)^t := by
      have h := scaled_rpow_ge_one ht hr hR0 (le_of_not_gt hsmall)
      nlinarith
    calc
      _ ≤ (pushMeasure μ).real (Metric.closedBall x R) := measureReal_mono (Metric.closedBall_subset_closedBall hrr.le)
      _ = 1*(pushMeasure μ).real (Metric.closedBall x R) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoef' measureReal_nonneg

/-- The reverse transfer is the source note's ball-sandwich argument. -/
theorem FReg_to_ray (μ : Measure Ray) [IsFiniteMeasure μ] {t : ℝ} (ht : regExp (pushMeasure μ) t) :
    rayRegExp μ t := by
  rcases ht with ⟨ht,C,hC,H⟩
  have h5 : 1≤(5:ℝ)^t := Real.one_le_rpow (by norm_num) ht
  refine ⟨ht,C*(5:ℝ)^t,by nlinarith,?_⟩
  intro x r R hr hrr hR
  have hR0 := hr.trans hrr
  have hratio0 : 0≤r/R := div_nonneg hr.le hR0.le
  have hcoef : 0≤C*(5:ℝ)^t*(r/R)^t := by positivity
  by_cases hsmall : 5*r<R
  · have hinner : Metric.closedBall x r⊆encode ⁻¹' Metric.closedBall (encode x) r := by
      intro y hy
      exact Metric.mem_closedBall.mpr ((biLip y x).2.trans (Metric.mem_closedBall.mp hy))
    have houter : encode ⁻¹' Metric.closedBall (encode x) (R/5)⊆Metric.closedBall x R := by
      intro y hy
      have HH := (biLip y x).1
      have hy' : dist (encode y) (encode x)≤R/5 := Metric.mem_closedBall.mp hy
      exact Metric.mem_closedBall.mpr (by linarith)
    have hRF : R/5<Metric.diam F := by
      have H' := F_diam_lower
      linarith
    have HH := H (encode x) r (R/5) hr (by linarith) hRF
    rw [show r/(R/5)=5*(r/R) by ring,Real.mul_rpow (by norm_num) hratio0,←mul_assoc] at HH
    rw [push_real μ Metric.isClosed_closedBall.measurableSet,push_real μ Metric.isClosed_closedBall.measurableSet] at HH
    exact (measureReal_mono hinner).trans (HH.trans (mul_le_mul_of_nonneg_left (measureReal_mono houter) hcoef))
  · have hcoef' : 1≤C*(5:ℝ)^t*(r/R)^t := by
      have h := scaled_rpow_ge_one ht hr hR0 (le_of_not_gt hsmall)
      nlinarith
    calc
      _ ≤ μ.real (Metric.closedBall x R) := measureReal_mono (Metric.closedBall_subset_closedBall hrr.le)
      _ = 1*μ.real (Metric.closedBall x R) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoef' measureReal_nonneg

theorem regDim_transfer (μ : Measure Ray) [IsFiniteMeasure μ] :
    rayRegDim μ=regDim (pushMeasure μ) := by
  unfold rayRegDim regDim
  congr 1
  ext t
  exact ⟨rayReg_to_F μ,FReg_to_ray μ⟩

theorem ray_regDim_lt (μ : Measure Ray) [IsFiniteMeasure μ] (hs : rayFullSupport μ) :
    rayRegDim μ<sDim := by
  rw [regDim_transfer]
  exact regDim_lt _ (ray_support_push μ hs)

theorem ray_regDim_lt_lower (μ : Measure Ray) [IsFiniteMeasure μ] (hs : rayFullSupport μ) :
    rayRegDim μ<rayLowerDim := by rw [rayLowerDim_eq]; exact ray_regDim_lt μ hs

#print axioms rayReg_to_F
#print axioms FReg_to_ray
#print axioms regDim_transfer
#print axioms ray_regDim_lt
end
end LowerAssouad
