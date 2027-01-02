import Core
import Avg
import Joint
import Mathlib.Analysis.Convex.Deriv
namespace Qi
open MeasureTheory Set Filter
open scoped Topology
variable {Ω : Type*} [MeasurableSpace Ω]
noncomputable def logMean (z : Ω→ℝ) (μ : Measure Ω) (r s : ℝ) : ℝ :=
  ∫v in (0:ℝ)..1, mean z μ ((1-v)*r+v*s)
noncomputable def weightedMean (z : Ω→ℝ) (μ : Measure Ω) (r s : ℝ) :=
  Real.exp (logMean z μ r s)
def Pos (z : Ω→ℝ) (μ : Measure Ω) : Prop :=
  (∀ r>0, ConcaveOn ℝ (Ioi 0) (logMean z μ r)) ∧
  (∀ s>0, ConcaveOn ℝ (Ioi 0) (fun r => logMean z μ r s))
def Neg (z : Ω→ℝ) (μ : Measure Ω) : Prop :=
  (∀ r<0, ConvexOn ℝ (Iio 0) (logMean z μ r)) ∧
  (∀ s<0, ConvexOn ℝ (Iio 0) (fun r => logMean z μ r s))
def JointPos (z : Ω→ℝ) (μ : Measure Ω) : Prop :=
  ConcaveOn ℝ (Ioi 0 ×ˢ Ioi 0) (fun p : ℝ×ℝ => logMean z μ p.1 p.2)
def JointNeg (z : Ω→ℝ) (μ : Measure Ω) : Prop :=
  ConvexOn ℝ (Iio 0 ×ˢ Iio 0) (fun p : ℝ×ℝ => logMean z μ p.1 p.2)
variable {z : Ω→ℝ} {μ : Measure Ω} (hf : Full z μ) (hn : μ ≠ 0)
include hf hn
lemma mean_cont : Continuous (mean z μ) :=
  continuous_iff_continuousAt.mpr fun t => (meanD hf hn t).continuousAt
lemma var_cont : Continuous (variance z μ) :=
  continuous_iff_continuousAt.mpr fun t => (varD hf hn t).continuousAt
lemma skew_cont : Continuous (skew z μ) :=
  continuous_iff_continuousAt.mpr fun t => (skewD hf hn t).continuousAt
lemma mean_diag (t : ℝ) : logMean z μ t t = mean z μ t := by
  unfold logMean
  simp only [show ∀ v : ℝ, (1-v)*t+v*t=t from fun v => by ring]
  simp
lemma mean_div (r s : ℝ) (hrs : s ≠ r) : logMean z μ r s = (K z μ s - K z μ r)/(s-r) := by
  let f := fun v : ℝ => K z μ (r+v*(s-r))
  have D (v : ℝ) : HasDerivAt f (mean z μ (r+v*(s-r))*(s-r)) v := by
    have H : HasDerivAt (fun u:ℝ=>r+u*(s-r)) (s-r) v := by
      simpa only [one_mul] using (((hasDerivAt_id' v).mul_const (s-r)).const_add r)
    exact (KD hf hn _).comp v H
  have hc : Continuous (fun v : ℝ => mean z μ (r+v*(s-r))*(s-r)) := by
    exact ((mean_cont hf hn).comp (by fun_prop)).mul continuous_const
  have E := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => D v)
    (hc.intervalIntegrable (0:ℝ) 1)
  rw [intervalIntegral.integral_mul_const] at E
  have E' : (∫v in (0:ℝ)..1, mean z μ (r+v*(s-r))) = logMean z μ r s := by
    unfold logMean
    apply intervalIntegral.integral_congr
    intro v _
    congr 1 <;> ring
  rw [E'] at E
  have h1 : f 1 = K z μ s := by unfold f; congr 1 <;> ring
  have h0 : f 0 = K z μ r := by simp [f]
  rw [h1,h0] at E
  exact (eq_div_iff (sub_ne_zero.mpr hrs)).2 E
lemma mean_formula (r s : ℝ) (hrs : s ≠ r) :
    weightedMean z μ r s = (mom z μ 0 s / mom z μ 0 r) ^ (1/(s-r)) := by
  have hs := mom_pos hf hn s
  have hr := mom_pos hf hn r
  rw [weightedMean,mean_div hf hn r s hrs,Real.rpow_def_of_pos (div_pos hs hr),Real.log_div hs.ne' hr.ne']
  unfold K
  congr 1 <;> ring
lemma avg_diff (r s : ℝ) : DifferentiableAt ℝ (logMean z μ r) s := by
  have h := QiScalar.dav (w:=fun _ => 1) continuous_const (var_cont hf hn)
    (meanD hf hn) r s
  have E : QiScalar.av (fun _=>1) (mean z μ) r = logMean z μ r := by
    funext u; simp [QiScalar.av,logMean]
  rw [E] at h
  exact h.differentiableAt
lemma avg_diagD (r : ℝ) : HasDerivAt (deriv (logMean z μ r)) (skew z μ r/3) r :=
  QiScalar.diag (var_cont hf hn) (skew_cont hf hn) (meanD hf hn) (varD hf hn) r
lemma pos_skew (h : Pos z μ) (t : ℝ) (ht : 0<t) : skew z μ t≤0 := by
  have A := (h.1 t ht).antitoneOn_deriv (fun u _ => avg_diff hf hn t u)
  have H := A.derivWithin_nonpos (x:=t)
  rw [derivWithin_of_isOpen isOpen_Ioi ht, (avg_diagD hf hn t).deriv] at H
  linarith
lemma neg_skew (h : Neg z μ) (t : ℝ) (ht : t<0) : 0≤skew z μ t := by
  have A := (h.1 t ht).monotoneOn_deriv (fun u _ => avg_diff hf hn t u)
  have H := A.derivWithin_nonneg (x:=t)
  rw [derivWithin_of_isOpen isOpen_Iio ht, (avg_diagD hf hn t).deriv] at H
  linarith
lemma zero_skew (hp : Pos z μ) (hm : Neg z μ) : skew z μ 0 = 0 := by
  apply le_antisymm
  · have H : Tendsto (skew z μ) (𝓝[>] (0:ℝ)) (𝓝 (skew z μ 0)) :=
      (skew_cont hf hn).continuousAt.continuousWithinAt
    apply le_of_tendsto H
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact pos_skew hf hn hp t ht
  · have H : Tendsto (skew z μ) (𝓝[<] (0:ℝ)) (𝓝 (skew z μ 0)) :=
      (skew_cont hf hn).continuousAt.continuousWithinAt
    apply ge_of_tendsto H
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact neg_skew hf hn hm t ht
lemma joint_pos (hs : ∀ t>0, skew z μ t≤0) : JointPos z μ := by
  have h : ConcaveOn ℝ (Ioi 0) (mean z μ) := by
    apply concaveOn_of_deriv2_nonpos' (convex_Ioi _)
    · exact fun t _ => (meanD hf hn t).differentiableAt.differentiableWithinAt
    · rw [mean_deriv hf hn]
      exact fun t _ => (varD hf hn t).differentiableAt.differentiableWithinAt
    · intro t ht
      change deriv (deriv (mean z μ)) t ≤ 0
      rw [mean_deriv hf hn,var_deriv hf hn]
      exact hs t ht
  exact QiScalar.joint_concave (mean_cont hf hn) h
lemma joint_neg (hs : ∀ t<0, 0≤skew z μ t) : JointNeg z μ := by
  have h : ConvexOn ℝ (Iio 0) (mean z μ) := by
    apply convexOn_of_deriv2_nonneg' (convex_Iio _)
    · exact fun t _ => (meanD hf hn t).differentiableAt.differentiableWithinAt
    · rw [mean_deriv hf hn]
      exact fun t _ => (varD hf hn t).differentiableAt.differentiableWithinAt
    · intro t ht
      change 0 ≤ deriv (deriv (mean z μ)) t
      rw [mean_deriv hf hn,var_deriv hf hn]
      exact hs t ht
  exact QiScalar.joint_convex (mean_cont hf hn) h
end Qi
