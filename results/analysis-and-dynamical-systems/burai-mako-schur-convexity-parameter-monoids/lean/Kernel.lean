import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Set MeasureTheory Filter
open scoped ContDiff Convolution Topology
namespace BM
noncomputable section

/-- An explicit nonnegative smooth bump supported on [-e,e]. -/
def rawBump (e v : ℝ) : ℝ := Real.smoothTransition (e^2-v^2)

lemma rawBump_nn (e v : ℝ) : 0≤rawBump e v := Real.smoothTransition.nonneg _
lemma rawBump_cd (e : ℝ) : ContDiff ℝ ∞ (rawBump e) := by
  unfold rawBump
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))
lemma rawBump_zero {e v : ℝ} (he : 0≤e) (hv : e≤|v|) : rawBump e v=0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have H := mul_self_le_mul_self he hv
  rw [←pow_two,←pow_two,←abs_pow,abs_of_nonneg (sq_nonneg v)] at H
  linarith
lemma rawBump_compact {e : ℝ} (he : 0≤e) : HasCompactSupport (rawBump e) := by
  apply exists_compact_iff_hasCompactSupport.1
  refine ⟨Icc (-e) e,isCompact_Icc,fun v hv=>?_⟩
  apply rawBump_zero he
  exact (not_lt.mp (fun h => hv (abs_le.mp h.le)))
lemma rawBump_int {e : ℝ} (he : 0≤e) : Integrable (rawBump e) :=
  (rawBump_cd e).continuous.integrable_of_hasCompactSupport (rawBump_compact he)
lemma rawBump_mass {e : ℝ} (he : 0<e) : 0<∫ v,rawBump e v := by
  apply integral_pos_of_integrable_nonneg_nonzero (x:=(0:ℝ)) (rawBump_cd e).continuous
    (rawBump_int he.le) (fun v=>rawBump_nn e v)
  apply ne_of_gt
  apply Real.smoothTransition.pos_of_pos
  simp only [zero_pow (by decide : (2:ℕ)≠0),sub_zero]
  exact sq_pos_of_pos he

def kernel (e v : ℝ) : ℝ := rawBump e v/(∫ z,rawBump e z)
lemma kernel_nn {e : ℝ} (he : 0<e) (v : ℝ) : 0≤kernel e v :=
  div_nonneg (rawBump_nn e v) (rawBump_mass he).le
lemma kernel_cd (e : ℝ) : ContDiff ℝ ∞ (kernel e) :=
  (rawBump_cd e).div_const _
lemma kernel_zero {e v : ℝ} (he : 0≤e) (hv : e≤|v|) : kernel e v=0 := by
  unfold kernel; rw [rawBump_zero he hv,zero_div]
lemma kernel_compact {e : ℝ} (he : 0≤e) : HasCompactSupport (kernel e) := by
  apply exists_compact_iff_hasCompactSupport.1
  refine ⟨Icc (-e) e,isCompact_Icc,fun v hv=>?_⟩
  apply kernel_zero he
  exact not_lt.mp (fun h => hv (abs_le.mp h.le))
lemma kernel_int {e : ℝ} (he : 0≤e) : Integrable (kernel e) :=
  (kernel_cd e).continuous.integrable_of_hasCompactSupport (kernel_compact he)
lemma kernel_mass {e : ℝ} (he : 0<e) : ∫ v,kernel e v=1 := by
  unfold kernel
  rw [integral_div,div_self (rawBump_mass he).ne']

/-- Average with respect to the explicit probability kernel. -/
def avg (e : ℝ) (f : ℝ→ℝ) (u : ℝ) : ℝ :=
  ∫ v,kernel e v*f (u-v)

lemma avg_int {e : ℝ} (he : 0<e) {f : ℝ→ℝ} (hf : Continuous f) (u : ℝ) :
    Integrable (fun v=>kernel e v*f (u-v)) := by
  have H := (kernel_compact he.le).convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (kernel_cd e).continuous (hf.locallyIntegrable (μ:=volume)) u
  exact H
lemma avg_cd {e : ℝ} (he : 0<e) {f : ℝ→ℝ} (hf : Continuous f) :
    ContDiff ℝ ∞ (avg e f) := by
  exact (kernel_compact he.le).contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (kernel_cd e) (hf.locallyIntegrable (μ:=volume))
lemma avg_upper {e : ℝ} (he : 0<e) {f : ℝ→ℝ} (hf : Continuous f) {u C : ℝ}
    (h : ∀ v, |v|≤e → f (u-v)≤C) : avg e f u≤C := by
  unfold avg
  have H := integral_mono (avg_int he hf u) ((kernel_int he.le).mul_const C) (fun v=>?_ )
  · simpa only [integral_mul_const,kernel_mass he,one_mul] using H
  · rcases le_or_gt |v| e with hv|hv
    · exact mul_le_mul_of_nonneg_left (h v hv) (kernel_nn he v)
    · rw [kernel_zero he.le hv.le,zero_mul,zero_mul]
lemma avg_lower {e : ℝ} (he : 0<e) {f : ℝ→ℝ} (hf : Continuous f) {u C : ℝ}
    (h : ∀ v, |v|≤e → C≤f (u-v)) : C≤avg e f u := by
  unfold avg
  have H := integral_mono ((kernel_int he.le).mul_const C) (avg_int he hf u) (fun v=>?_ )
  · simpa only [integral_mul_const,kernel_mass he,one_mul] using H
  · rcases le_or_gt |v| e with hv|hv
    · exact mul_le_mul_of_nonneg_left (h v hv) (kernel_nn he v)
    · rw [kernel_zero he.le hv.le,zero_mul,zero_mul]
lemma avg_translate {e : ℝ} (he : 0<e) {f : ℝ→ℝ} (hf : Continuous f) {s : ℝ}
    (h : ∀ u,f (u+s)≤f u) (u : ℝ) : avg e f (u+s)≤avg e f u := by
  unfold avg
  apply integral_mono (avg_int he hf _) (avg_int he hf _)
  intro v
  apply mul_le_mul_of_nonneg_left _ (kernel_nn he v)
  rw [show u+s-v=u-v+s by ring]
  exact h _
end
end BM
