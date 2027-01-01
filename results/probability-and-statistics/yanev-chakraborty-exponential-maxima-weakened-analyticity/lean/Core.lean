import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FunProp
open MeasureTheory Set Filter
open scoped Interval
noncomputable section
namespace Maxima

def avg (h : ℝ → ℝ) : ℝ := ∫ v in Icc (0:ℝ) 1, h v

def w (d : ℕ) (v : ℝ) : ℝ := d * (1-v)^(d-1)

def mix (d : ℕ) (h : ℝ → ℝ) : ℝ := avg (fun v => w d v * h v)

def cube (m : ℕ) (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  (avg (fun v => f (z*v)))^m

def down (m : ℕ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, z => cube m f z
  | r+1, z => mix (m+r+1) (fun v =>
      f ((m+r+1:ℕ)*z*v) * down m f r (z*(1-v)))

def sumCoord (m : ℕ) (h : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, z => m * avg (fun v => h (z*v))
  | r+1, z => mix (m+r+1) (fun v =>
      h ((m+r+1:ℕ)*z*v) + sumCoord m h r (z*(1-v)))

theorem avg_interval (h : ℝ → ℝ) : avg h = ∫ v in (0:ℝ)..1, h v := by
  rw [avg, intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

theorem avg_cont (F : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry F)) :
    Continuous (fun z => avg (F z)) :=
  continuous_parametric_integral_of_continuous hf isCompact_Icc

theorem avg_int {h : ℝ → ℝ} (hh : Continuous h) : IntegrableOn h (Icc (0:ℝ) 1) :=
  hh.continuousOn.integrableOn_compact isCompact_Icc

theorem avg_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ v ∈ Icc (0:ℝ) 1, f v ≤ g v) : avg f ≤ avg g :=
  setIntegral_mono_on (avg_int hf) (avg_int hg) measurableSet_Icc h

theorem avg_congr {f g : ℝ → ℝ} (h : ∀ v ∈ Icc (0:ℝ) 1, f v = g v) :
    avg f = avg g := setIntegral_congr_fun measurableSet_Icc h

theorem avg_const (c : ℝ) : avg (fun _ => c) = c := by
  rw [avg_interval]; simp

theorem avg_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    avg (fun v => f v + g v) = avg f + avg g :=
  integral_add (avg_int hf) (avg_int hg)

theorem avg_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    avg (fun v => f v - g v) = avg f - avg g :=
  integral_sub (avg_int hf) (avg_int hg)

theorem avg_mul (a : ℝ) (f : ℝ → ℝ) :
    avg (fun v => a * f v) = a * avg f := integral_const_mul a f

theorem w_cont (d : ℕ) : Continuous (w d) := by unfold w; fun_prop

theorem w_nonneg (d : ℕ) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    0 ≤ w d v := by
  unfold w
  exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr hv.2) _)

theorem mix_cont (d : ℕ) (F : ℝ → ℝ → ℝ)
    (hf : Continuous (Function.uncurry F)) :
    Continuous (fun z => mix d (F z)) := by
  apply avg_cont
  exact ((w_cont d).comp continuous_snd).mul hf

theorem mix_mono {d : ℕ} {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ v ∈ Icc (0:ℝ) 1, f v ≤ g v) :
    mix d f ≤ mix d g :=
  avg_mono ((w_cont d).mul hf) ((w_cont d).mul hg)
    (fun v hv => mul_le_mul_of_nonneg_left (h v hv) (w_nonneg d hv))

theorem mix_congr {d : ℕ} {f g : ℝ → ℝ}
    (h : ∀ v ∈ Icc (0:ℝ) 1, f v = g v) : mix d f = mix d g :=
  avg_congr (fun v hv => congrArg (fun x => w d v * x) (h v hv))

theorem mix_add (d : ℕ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    mix d (fun v => f v + g v) = mix d f + mix d g := by
  unfold mix
  simp only [mul_add]
  exact avg_add ((w_cont d).mul hf) ((w_cont d).mul hg)

theorem mix_sub (d : ℕ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    mix d (fun v => f v - g v) = mix d f - mix d g := by
  unfold mix
  simp only [mul_sub]
  exact avg_sub ((w_cont d).mul hf) ((w_cont d).mul hg)

theorem mix_mul (d : ℕ) (a : ℝ) (f : ℝ → ℝ) :
    mix d (fun v => a * f v) = a * mix d f := by
  unfold mix
  simp_rw [mul_left_comm (w d _)]
  exact avg_mul a _

theorem cube_cont (m : ℕ) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (cube m f) := by
  apply Continuous.pow _ _
  apply avg_cont
  exact hf.comp (continuous_fst.mul continuous_snd)

theorem down_cont (m r : ℕ) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (down m f r) := by
  induction r with
  | zero => exact cube_cont m hf
  | succ r ih =>
    rw [show down m f (r+1) = fun z => mix (m+r+1) (fun v =>
      f ((m+r+1:ℕ)*z*v) * down m f r (z*(1-v))) by rfl]
    apply mix_cont
    exact (hf.comp (continuous_const.mul continuous_fst |>.mul continuous_snd)).mul
      (ih.comp (continuous_fst.mul (continuous_const.sub continuous_snd)))

theorem sum_cont (m r : ℕ) {h : ℝ → ℝ} (hh : Continuous h) :
    Continuous (sumCoord m h r) := by
  induction r with
  | zero =>
    apply Continuous.mul continuous_const
    exact avg_cont _ (hh.comp (continuous_fst.mul continuous_snd))
  | succ r ih =>
    rw [show sumCoord m h (r+1) = fun z => mix (m+r+1) (fun v =>
      h ((m+r+1:ℕ)*z*v) + sumCoord m h r (z*(1-v))) by rfl]
    apply mix_cont
    exact (hh.comp (continuous_const.mul continuous_fst |>.mul continuous_snd)).add
      (ih.comp (continuous_fst.mul (continuous_const.sub continuous_snd)))

end Maxima
