import Base
import KernelEstimates
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Tactic.FieldSimp

noncomputable section
open Complex Real Metric Set MeasureTheory InnerProductSpace
namespace ErdosGap

def pk (c : ℂ) (s : ℝ) (w z : ℂ) : ℝ :=
    (s^2-‖w-c‖^2)/‖z-w‖^2

/-- The classical Poisson integral formula for harmonic functions on a neighbourhood
of a closed disk; Kargar (2024), Theorem 4.2 (4.1), in Euclidean kernel form. -/
def PoissonInput : Prop := ∀ (f : ℂ → ℝ) (c : ℂ) (s : ℝ) (w : ℂ),
    0<s → HarmonicOnNhd f (closedBall c s) → w ∈ ball c s →
    circleAverage (fun z => pk c s w z * f z) c s = f w

lemma pk_cont {c w : ℂ} {s : ℝ} (hw : w∈ball c s) :
    ContinuousOn (pk c s w) (sphere c s) := by
  have hn : ∀ z ∈ sphere c s, ‖z-w‖^2 ≠ 0 := by
    intro z hz
    have H : z ≠ w := by
      intro he; subst z; exact (mem_ball.1 hw).ne (mem_sphere.1 hz)
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr H))
  unfold pk
  exact continuousOn_const.div (by fun_prop) hn

lemma pk_integrable {f : ℂ → ℝ} {c w : ℂ} {s : ℝ} (hs : 0 < s)
    (hf : HarmonicOnNhd f (closedBall c s)) (hw : w∈ball c s) :
    CircleIntegrable (fun z => pk c s w z * f z) c s :=
  ((pk_cont hw).mul (hf.continuousOn.mono sphere_subset_closedBall)).circleIntegrable hs.le

lemma pk_pair {c z : ℂ} {s : ℝ} (hs : 0<s) (hz : z∈sphere c s) :
    (15/17:ℝ) ≤ (pk c s (c+((s/4:ℝ):ℂ)*I) z + pk c s (c-((s/4:ℝ):ℂ)*I) z)/2 := by
  let v := (z-c).im
  have hnorm : ‖z-c‖=s := by simpa [mem_sphere_iff_norm] using hz
  have hv : |v/s| ≤ 1 := by
    rw [abs_div,abs_of_pos hs,div_le_iff₀ hs,one_mul]
    exact (Complex.abs_im_le_norm _).trans_eq hnorm
  have hcp : ‖c+((s/4:ℝ):ℂ)*I-c‖=s/4 := by
    rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),Complex.norm_I,mul_one]
  have hcm : ‖c-((s/4:ℝ):ℂ)*I-c‖=s/4 := by
    rw [show c-((s/4:ℝ):ℂ)*I-c = -(((s/4:ℝ):ℂ)*I) by ring,norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),Complex.norm_I,mul_one]
  have hS : ((z-c).re)^2 + v^2=s^2 := by
    rw [← hnorm,Complex.sq_norm,Complex.normSq_apply]; unfold v; ring
  have hp : ‖z-(c+((s/4:ℝ):ℂ)*I)‖^2 = s^2+(s/4)^2-2*(s/4)*v := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero,zero_add,mul_one]
    unfold v at hS ⊢
    simp only [Complex.sub_re,Complex.sub_im] at hS ⊢
    nlinarith only [hS]
  have hm : ‖z-(c-((s/4:ℝ):ℂ)*I)‖^2 = s^2+(s/4)^2+2*(s/4)*v := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero,zero_add,mul_one]
    unfold v at hS ⊢
    simp only [Complex.sub_re,Complex.sub_im] at hS ⊢
    nlinarith only [hS]
  have eqp : (s^2-(s/4)^2)/(s^2+(s/4)^2-2*(s/4)*v) =
      (1-(1/4:ℝ)^2)/(1+(1/4:ℝ)^2-2*(1/4:ℝ)*(v/s)) := by
    have he : s^2+(s/4)^2-2*(s/4)*v = s^2*(1+(1/4:ℝ)^2-2*(1/4:ℝ)*(v/s)) := by field_simp <;> ring
    rw [he,show s^2-(s/4)^2=s^2*(1-(1/4:ℝ)^2) by ring,mul_div_mul_left _ _ (pow_ne_zero _ hs.ne')]
  have eqm : (s^2-(s/4)^2)/(s^2+(s/4)^2+2*(s/4)*v) =
      (1-(1/4:ℝ)^2)/(1+(1/4:ℝ)^2+2*(1/4:ℝ)*(v/s)) := by
    have he : s^2+(s/4)^2+2*(s/4)*v = s^2*(1+(1/4:ℝ)^2+2*(1/4:ℝ)*(v/s)) := by field_simp <;> ring
    rw [he,show s^2-(s/4)^2=s^2*(1-(1/4:ℝ)^2) by ring,mul_div_mul_left _ _ (pow_ne_zero _ hs.ne')]
  unfold pk
  rw [hcp,hcm,hp,hm,eqp,eqm]
  convert KernelEstimates.paired (a := (1/4:ℝ)) (by norm_num) (by norm_num) hv using 1 <;> norm_num

lemma paired_Harnack (poisson : PoissonInput) {f : ℂ→ℝ} {c : ℂ} {s : ℝ}
    (hs : 0<s) (hf : HarmonicOnNhd f (closedBall c s))
    (hn : ∀ z∈sphere c s, 0≤f z)
    (he : f (c+((s/4:ℝ):ℂ)*I) = f (c-((s/4:ℝ):ℂ)*I)) :
    (15/17:ℝ)*f c ≤ f (c+((s/4:ℝ):ℂ)*I) := by
  let w := c+((s/4:ℝ):ℂ)*I
  let w' := c-((s/4:ℝ):ℂ)*I
  have hw : w∈ball c s := by
    rw [mem_ball_iff_norm]; simp [w,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]; linarith
  have hw' : w'∈ball c s := by
    rw [mem_ball_iff_norm,show w'-c=-(((s/4:ℝ):ℂ)*I) by unfold w'; ring]
    simp [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]; linarith
  let f1 := fun z => pk c s w z * f z
  let f2 := fun z => pk c s w' z * f z
  have hf1 : CircleIntegrable f1 c s := pk_integrable hs hf hw
  have hf2 : CircleIntegrable f2 c s := pk_integrable hs hf hw'
  have hf0 : CircleIntegrable f c s := (hf.continuousOn.mono sphere_subset_closedBall).circleIntegrable hs.le
  have hlf : CircleIntegrable ((15/17:ℝ) • f) c s := by
    exact ((hf.continuousOn.mono sphere_subset_closedBall).const_smul (15/17:ℝ)).circleIntegrable hs.le
  have hrf : CircleIntegrable ((1/2:ℝ) • (f1+f2)) c s := by
    have hc1 : ContinuousOn f1 (sphere c s) := (pk_cont hw).mul (hf.continuousOn.mono sphere_subset_closedBall)
    have hc2 : ContinuousOn f2 (sphere c s) := (pk_cont hw').mul (hf.continuousOn.mono sphere_subset_closedBall)
    exact ((hc1.add hc2).const_smul (1/2:ℝ)).circleIntegrable hs.le
  have H := circleAverage_mono hlf hrf (fun z hz => by
    rw [abs_of_pos hs] at hz
    change (15/17:ℝ)*f z ≤ (1/2:ℝ)*(f1 z+f2 z)
    have hp := mul_le_mul_of_nonneg_right (pk_pair hs hz) (hn z hz)
    dsimp [f1,f2,w,w']
    nlinarith only [hp])
  simp only [circleAverage_smul,smul_eq_mul,circleAverage_add hf1 hf2] at H
  -- The closed ball radius agrees with |s| because s>0.
  have Hc' : circleAverage f c s = f c := by
    apply InnerProductSpace.HarmonicOnNhd.circleAverage_eq
    simpa [abs_of_pos hs] using hf
  rw [Hc'] at H
  change (15/17:ℝ)*f c ≤ (1/2:ℝ)*(circleAverage (fun z => pk c s w z*f z) c s + circleAverage (fun z => pk c s w' z*f z) c s) at H
  rw [poisson f c s w hs hf hw,poisson f c s w' hs hf hw'] at H
  change f w=f w' at he
  rwa [← he,show (1/2:ℝ)*(f w+f w)=f w by ring] at H

lemma pk_third {c w z : ℂ} {s : ℝ} (hs : 0<s) (hw : ‖w-c‖≤s/2)
    (hz : z∈sphere c s) : (1/3:ℝ)≤pk c s w z := by
  have hz' : ‖z-c‖=s := by simpa [mem_sphere_iff_norm] using hz
  have hzw := norm_sub_le (z-c) (w-c)
  rw [show z-c-(w-c)=z-w by ring,hz'] at hzw
  have hn : 0<‖z-w‖ := by
    by_contra! h; have H := norm_eq_zero.mp (le_antisymm h (norm_nonneg _)); have e := sub_eq_zero.mp H
    subst z; linarith
  unfold pk
  rw [le_div_iff₀ (by positivity)]
  have h1 : ‖z-w‖^2 ≤ (s+s/2)^2 := by gcongr; linarith
  have h2 : ‖w-c‖^2 ≤ (s/2)^2 := by gcongr
  nlinarith only [h1,h2]

lemma Harnack_third (poisson : PoissonInput) {f : ℂ→ℝ} {c w : ℂ} {s : ℝ}
    (hs : 0<s) (hf : HarmonicOnNhd f (closedBall c s))
    (hn : ∀ z∈sphere c s, 0≤f z) (hw : ‖w-c‖≤s/2) :
    f c/3 ≤ f w := by
  have hw' : w∈ball c s := mem_ball_iff_norm.2 (hw.trans_lt (by linarith))
  have hf0 : CircleIntegrable f c s := (hf.continuousOn.mono sphere_subset_closedBall).circleIntegrable hs.le
  have hlf : CircleIntegrable ((1/3:ℝ) • f) c s := by
    exact ((hf.continuousOn.mono sphere_subset_closedBall).const_smul (1/3:ℝ)).circleIntegrable hs.le
  have H := circleAverage_mono hlf (pk_integrable hs hf hw') (fun z hz => by
    rw [abs_of_pos hs] at hz
    exact mul_le_mul_of_nonneg_right (pk_third hs hw hz) (hn z hz))
  simp only [circleAverage_smul,smul_eq_mul] at H
  have Hc : circleAverage f c s = f c := by
    apply InnerProductSpace.HarmonicOnNhd.circleAverage_eq
    simpa [abs_of_pos hs] using hf
  rw [Hc,poisson f c s w hs hf hw'] at H
  linarith
end ErdosGap
