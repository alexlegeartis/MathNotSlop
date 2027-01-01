module
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section
open scoped ENNReal NNReal Topology
open MeasureTheory Filter
namespace TDBF
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
noncomputable abbrev L2 := MeasureTheory.Lp ℂ 2 μ

noncomputable def oneL : L2 μ := (memLp_const (1:ℂ)).toLp (fun _=>1)
theorem oneL_ae : (oneL μ : Ω→ℂ)=ᵐ[μ](fun _=>1) := MemLp.coeFn_toLp _
theorem lp_integrable (f : L2 μ) : Integrable f μ := (Lp.memLp f).integrable (by norm_num)
theorem lp_norm_int (f : L2 μ) : ∫ x, ‖f x‖ ∂μ ≤ ‖f‖ := by
  rw [integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable f),Lp.norm_def]
  apply ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
  rw [←eLpNorm_one_eq_lintegral_enorm]
  exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) (Lp.aestronglyMeasurable f)

def PositiveL (f : L2 μ) : Prop := ∀ᵐ x ∂μ, 0≤(f x).re ∧ (f x).im=0

theorem oneL_positive : PositiveL μ (oneL μ) := by
  filter_upwards [oneL_ae μ] with x hx
  simp [hx]

/-- Concrete square-integrable kernel representation. Existence of the compact
continuous linear map with this integral formula is the standard Hilbert–Schmidt
kernel theorem, kept as a separately identified literature input. -/
structure KernelOp where
  W : Ω×Ω→ℝ
  measurableW : Measurable W
  unitBound : ∀ x y, 0≤W (x,y) ∧ W (x,y)≤1
  T : L2 μ →L[ℂ] L2 μ
  compactT : IsCompactOperator T
  repr : ∀ f : L2 μ, (T f : Ω→ℂ)=ᵐ[μ] fun x=>∫ y, (W (x,y):ℂ)*f y ∂μ

variable {μ}
theorem KernelOp.sectionMeasurable (K : KernelOp μ) (x : Ω) :
    Measurable fun y=> (K.W (x,y):ℂ) :=
  Complex.continuous_ofReal.measurable.comp
    (K.measurableW.comp (measurable_const.prodMk measurable_id))

theorem KernelOp.weighted_norm_le (K : KernelOp μ) (x y : Ω) (z : ℂ) :
    ‖(K.W (x,y):ℂ)*z‖≤‖z‖ := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (K.unitBound x y).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (K.unitBound x y).2

theorem KernelOp.weighted_integrable (K : KernelOp μ) (x : Ω) (f : L2 μ) :
    Integrable (fun y=>(K.W (x,y):ℂ)*f y) μ := by
  apply (lp_integrable μ f).norm.mono'
  · exact (K.sectionMeasurable x).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)
  · exact ae_of_all _ fun y=>K.weighted_norm_le x y (f y)

theorem KernelOp.point_bound (K : KernelOp μ) (f : L2 μ) :
    ∀ᵐ x ∂μ, ‖K.T f x‖≤∫ y,‖f y‖ ∂μ := by
  filter_upwards [K.repr f] with x hx
  rw [hx]
  apply (norm_integral_le_integral_norm _).trans
  exact integral_mono_ae (K.weighted_integrable x f).norm (lp_integrable μ f).norm
    (ae_of_all _ fun y=>K.weighted_norm_le x y (f y))

theorem KernelOp.uniform (K : KernelOp μ) (f : L2 μ) :
    ∀ᵐ x ∂μ, ‖K.T f x‖≤‖f‖ := by
  filter_upwards [K.point_bound f] with x hx
  exact hx.trans (lp_norm_int μ f)

theorem KernelOp.positive_integral (K : KernelOp μ) (x : Ω) {f : L2 μ} (hf : PositiveL μ f) :
    (∫ y, (K.W (x,y):ℂ)*f y ∂μ)=
      ((∫ y,K.W (x,y)*(f y).re ∂μ : ℝ):ℂ) := by
  rw [←integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [hf] with y hy
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,hy.2]

theorem KernelOp.weighted_re_integrable (K : KernelOp μ) (x : Ω) (f : L2 μ) :
    Integrable (fun y=>K.W (x,y)*(f y).re) μ := by
  simpa [Complex.mul_re] using (K.weighted_integrable x f).re

theorem KernelOp.positive (K : KernelOp μ) {f : L2 μ} (hf : PositiveL μ f) :
    PositiveL μ (K.T f) := by
  filter_upwards [K.repr f] with x hx
  rw [hx,K.positive_integral x hf]
  simp only [Complex.ofReal_re,Complex.ofReal_im,and_true]
  apply integral_nonneg_of_ae
  filter_upwards [hf] with y hy
  exact mul_nonneg (K.unitBound x y).1 hy.1

theorem KernelOp.dom_scaled (K : KernelOp μ) {f g : L2 μ} (hg : PositiveL μ g)
    {c : ℝ} (hc : 0≤c) (h : ∀ᵐ x ∂μ, ‖f x‖≤c*(g x).re) :
    ∀ᵐ x ∂μ, ‖K.T f x‖≤c*(K.T g x).re := by
  filter_upwards [K.repr f,K.repr g] with x hxf hxg
  rw [hxf,hxg,K.positive_integral x hg,Complex.ofReal_re]
  apply (norm_integral_le_integral_norm _).trans
  rw [←integral_const_mul]
  apply integral_mono_ae (K.weighted_integrable x f).norm ((K.weighted_re_integrable x g).const_mul c)
  filter_upwards [h] with y hy
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (K.unitBound x y).1]
  calc
    _ ≤ K.W (x,y)*(c*(g y).re) := mul_le_mul_of_nonneg_left hy (K.unitBound x y).1
    _ = _ := by ring

noncomputable def KernelOp.profile (K : KernelOp μ) (n : ℕ) : L2 μ :=
  (K.T^n) (oneL μ)
theorem KernelOp.profile_zero (K : KernelOp μ) : K.profile 0=oneL μ := by simp [profile]
theorem KernelOp.profile_succ (K : KernelOp μ) (n : ℕ) : K.profile (n+1)=K.T (K.profile n) := by
  rw [profile,pow_succ']
  rfl
theorem KernelOp.profile_positive (K : KernelOp μ) (n : ℕ) : PositiveL μ (K.profile n) := by
  induction n with
  | zero => rw [K.profile_zero]; exact oneL_positive μ
  | succ n ih => rw [K.profile_succ]; exact K.positive ih

noncomputable def KernelOp.moment (K : KernelOp μ) (n : ℕ) : ℂ :=
  ∫ x,K.profile n x ∂μ

theorem KernelOp.moment_re_nonneg (K : KernelOp μ) (n:ℕ) : 0≤(K.moment n).re := by
  unfold moment
  have hre : (∫ x,K.profile n x ∂μ).re=∫ x,(K.profile n x).re ∂μ :=
    (integral_re (lp_integrable μ _)).symm
  rw [hre]
  apply integral_nonneg_of_ae
  filter_upwards [K.profile_positive n] with x hx
  exact hx.1

theorem KernelOp.power_dom (K : KernelOp μ) (f : L2 μ) (n : ℕ) :
    ∀ᵐ x ∂μ, ‖(K.T^(n+1)) f x‖≤‖f‖*(K.profile n x).re := by
  induction n with
  | zero =>
    rw [K.profile_zero,pow_one]
    filter_upwards [K.uniform f,oneL_ae μ] with x hx he
    simpa [he] using hx
  | succ n ih =>
    rw [K.profile_succ,pow_succ']
    change ∀ᵐ x ∂μ, ‖K.T ((K.T^(n+1)) f) x‖≤‖f‖*(K.T (K.profile n) x).re
    exact K.dom_scaled (K.profile_positive n) (norm_nonneg _) ih

theorem KernelOp.power_shift_bound (K : KernelOp μ) (n : ℕ) :
    ‖K.T^(n+2)‖≤‖K.moment n‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro f
  have hp := K.power_dom f n
  have hh : ∀ᵐ x ∂μ, ‖(K.T^(n+2)) f x‖≤‖K.moment n‖*‖f‖ := by
    rw [show n+2=n+1+1 by omega,pow_succ']
    change ∀ᵐ x∂μ, ‖K.T ((K.T^(n+1)) f) x‖≤_
    filter_upwards [K.point_bound ((K.T^(n+1)) f)] with x hx
    apply hx.trans
    have hc : ∫ x,‖(K.T^(n+1)) f x‖ ∂μ ≤ ∫ x,‖f‖*(K.profile n x).re ∂μ :=
      integral_mono_ae (lp_integrable μ _).norm ((lp_integrable μ _).re.const_mul ‖f‖) hp
    have hre : (∫ x,K.profile n x ∂μ).re=∫ x,(K.profile n x).re ∂μ :=
      (integral_re (lp_integrable μ _)).symm
    rw [integral_const_mul,←hre] at hc
    change _ ≤ ‖f‖ * (K.moment n).re at hc
    exact hc.trans (by rw [mul_comm ‖K.moment n‖]; exact mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (norm_nonneg f))
  have hnorm := Lp.norm_le_of_ae_bound (C:=‖K.moment n‖*‖f‖) (by positivity) hh
  simpa [measureUnivNNReal] using hnorm

#print axioms TDBF.KernelOp.power_shift_bound
end TDBF
