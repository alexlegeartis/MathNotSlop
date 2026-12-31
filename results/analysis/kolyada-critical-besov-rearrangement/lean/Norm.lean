import Step
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
namespace Kolyada
noncomputable section

def L (p : ℝ) (μ : Measure ℝ) (f : ℝ → ℝ) : ℝ≥0∞ :=
  eLpNorm f (ENNReal.ofReal p) μ

theorem L_indicator {p a b v : ℝ} (hp : 0 < p) (hv : 0 ≤ v) (hab : a ≤ b) :
    L p volume ((Icc a b).indicator (fun _ => v)) = ENNReal.ofReal (v*(b-a)^(1/p)) := by
  unfold L
  rw [eLpNorm_indicator_const measurableSet_Icc (by simpa using hp) ENNReal.ofReal_ne_top,
    Real.enorm_eq_ofReal hv, ENNReal.toReal_ofReal hp.le, Real.volume_Icc,
    ENNReal.ofReal_rpow_of_nonneg (sub_nonneg.mpr hab) (by positivity),
    ← ENNReal.ofReal_mul hv]

theorem L_bound {p a b v : ℝ} (hp : 0 < p) (hv : 0 ≤ v) (hab : a ≤ b) (f : ℝ → ℝ)
    (hbound : ∀ x, |f x| ≤ v) (hs : ∀ x, x ∉ Icc a b → f x = 0) :
    L p volume f ≤ ENNReal.ofReal (v*(b-a)^(1/p)) := by
  rw [← L_indicator hp hv hab]
  unfold L
  apply eLpNorm_mono
  intro x
  simp only [Real.norm_eq_abs]
  by_cases hx : x ∈ Icc a b
  · rw [indicator_of_mem hx,abs_of_nonneg hv]
    exact hbound x
  · rw [indicator_of_notMem hx,hs x hx,abs_zero]

theorem L_lower {p a b v : ℝ} (hp : 0 < p) (hv : 0 ≤ v) (hab : a ≤ b)
    {μ : Measure ℝ} (hμ : volume.restrict (Icc a b) ≤ μ) (f : ℝ → ℝ)
    (hbound : ∀ x ∈ Icc a b, v ≤ |f x|) :
    ENNReal.ofReal (v*(b-a)^(1/p)) ≤ L p μ f := by
  rw [← L_indicator hp hv hab]
  unfold L
  rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Icc]
  refine le_trans ?_ (eLpNorm_mono_measure _ hμ)
  apply eLpNorm_mono_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with x hx
  simpa [Real.norm_eq_abs,abs_of_nonneg hv] using hbound x hx

theorem cont_dif (k : ℕ) {f : ℝ → ℝ} (hf : Continuous f) (h : ℝ) : Continuous (dif k f h) := by
  by_cases hk : k=2
  · simp [dif,hk,d2]
    exact ((hf.comp (by fun_prop)).sub (continuous_const.mul (hf.comp (by fun_prop)))).add hf
  · simp [dif,hk,d3]
    exact (((hf.comp (by fun_prop)).sub (continuous_const.mul (hf.comp (by fun_prop)))).add
      (continuous_const.mul (hf.comp (by fun_prop)))).sub hf

theorem L_sum {p : ℝ} (hp : 1 ≤ p) {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i, Continuous (f i)) :
    L p volume (fun x => ∑ i ∈ s, f i x) ≤ ∑ i ∈ s, L p volume (f i) := by
  unfold L
  rw [show (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, f i by ext x; simp [Finset.sum_apply]]
  exact (eLpNorm_sum_le (μ:=volume) (p:=ENNReal.ofReal p) (f:=f) (s:=s)
      (fun i _ => (hf i).aestronglyMeasurable) (by simpa using hp))

theorem L_neg (p : ℝ) (f : ℝ → ℝ) : L p volume (fun x => -f x) = L p volume f :=
  eLpNorm_neg f (ENNReal.ofReal p) volume

theorem L_add {p : ℝ} (hp : 1 ≤ p) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    L p volume (fun x => f x+g x) ≤ L p volume f+L p volume g := by
  exact eLpNorm_add_le hf.aestronglyMeasurable hg.aestronglyMeasurable (by simpa using hp)

theorem L_sub {p : ℝ} (hp : 1 ≤ p) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    L p volume (fun x => f x-g x) ≤ L p volume f+L p volume g := by
  exact eLpNorm_sub_le hf.aestronglyMeasurable hg.aestronglyMeasurable (by simpa using hp)

theorem dif_sum (k : ℕ) {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (h x : ℝ) :
    dif k (fun y => ∑ i ∈ s, f i y) h x = ∑ i ∈ s, dif k (f i) h x := by
  by_cases hk : k=2
  · simp [dif,hk,d2,Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_add_distrib]
  · simp [dif,hk,d3,Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_add_distrib]

theorem dif_sub (k : ℕ) (f g : ℝ → ℝ) (h x : ℝ) :
    dif k (fun y => f y-g y) h x = dif k f h x - dif k g h x := by
  by_cases hk : k=2 <;> simp [dif,hk,d2,d3] <;> ring

theorem dif_add (k : ℕ) (f g : ℝ → ℝ) (h x : ℝ) :
    dif k (fun y => f y+g y) h x = dif k f h x + dif k g h x := by
  by_cases hk : k=2 <;> simp [dif,hk,d2,d3] <;> ring

theorem dif_const (k : ℕ) (b h x : ℝ) : dif k (fun _ => b) h x = 0 := by
  by_cases hk : k=2 <;> simp [dif,hk,d2,d3] <;> ring

theorem L_fatou {p : ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} (C : ℝ≥0∞)
    (hf : ∀ i, Continuous (f i))
    (hlim : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (hb : ∀ n, L p volume (f n) ≤ C) : L p volume g ≤ C := by
  exact MeasureTheory.Lp.eLpNorm_le_of_ae_tendsto (.of_forall hb) (fun i => (hf i).aestronglyMeasurable) (.of_forall hlim)

end
end Kolyada
