module

public import Weiss.WhiteNoise
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The semigroup and the rows of its stochastic convolution

All times use the same white noise on the real line. The integrands vanish
off [0,t]. We only need a lower bound at the relaxation time of each row.
-/

@[expose] public section
noncomputable section
open MeasureTheory TopologicalSpace NormedSpace
open scoped lp InnerProductSpace

namespace Weiss

scoped instance : MeasurableSpace H := borel H
scoped instance : BorelSpace H := ⟨rfl⟩

scoped instance : SecondCountableTopology H := by
  let u : HilbertBasis ℕ ℝ H := ⟨LinearIsometryEquiv.refl ℝ H⟩
  have h := ((Set.countable_range u).isSeparable.span (R := ℝ)).closure
  rw [← Submodule.topologicalClosure_coe, u.dense_span, Submodule.top_coe] at h
  have := isSeparable_univ_iff.mp h
  exact UniformSpace.secondCountable_of_separable H

def coord (i : ℕ) : H →L[ℝ] ℝ := lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 i
@[simp] lemma coord_apply (i : ℕ) (x : H) : coord i x = x i := rfl

def S (t : ℝ) : H →L[ℝ] H := exp (t • -L)

lemma generator : HasDerivAt S (-L) 0 := by
  simpa only [zero_smul, exp_zero, one_mul] using! hasDerivAt_exp_smul_const (-L) (0 : ℝ)

lemma S_apply (t : ℝ) (x : H) (i : ℕ) :
    S t x i = Real.exp (-t * a i) * x i := by
  have hp (n : ℕ) : ((t • -L) ^ n) x i = (-t * a i)^n * x i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ']
      change t * -(a i * ((t • -L) ^ n) x i) = _
      rw [ih]; ring
  have h := ((exp_series_hasSum_exp' (𝕂 := ℝ) (t • -L)).mapL
    (ContinuousLinearMap.apply ℝ H x)).mapL (coord i)
  rw [Real.exp_eq_exp_ℝ]
  refine h.unique (((exp_series_hasSum_exp' (𝕂 := ℝ) (-t * a i)).mul_right (x i)).congr_fun ?_)
  intro n
  change (↑n.factorial : ℝ)⁻¹ * ((t • -L) ^ n) x i = _ * _
  rw [hp, smul_eq_mul, mul_assoc]

lemma semigroup (t s : ℝ) : S (t+s) = S t ∘L S s := by
  ext x i
  simp only [ContinuousLinearMap.comp_apply, S_apply, neg_add, add_mul, Real.exp_add, mul_assoc]

lemma decay_le {t : ℝ} (ht : 0 ≤ t) (i : ℕ) : Real.exp (-t * a i) ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (a_pos i).le)

lemma contraction {t : ℝ} (ht : 0 ≤ t) : ‖S t‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  refine lp.norm_mono (by norm_num) fun i => ?_
  rw [S_apply, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (decay_le ht i)

abbrev K := Lp H 2 (volume : Measure ℝ)

def row (t : ℝ) (i : ℕ) (u : ℝ) : H :=
  Real.exp (-(t-u) * a i) • B (unitVec ℝ i)

lemma row_adjoint (t : ℝ) (i : ℕ) (u : ℝ) :
    row t i u = (S (t-u) ∘L B).adjoint (unitVec ℝ i) := by
  apply ext_inner_right ℝ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left, basis_inner, ContinuousLinearMap.comp_apply,
      S_apply, row, real_inner_smul_left]
  congr 1
  exact B_positive.isSymmetric (unitVec ℝ i) y |>.trans (basis_inner i (B y))

lemma row_continuous (t : ℝ) (i : ℕ) : Continuous (row t i) := by
  unfold row
  fun_prop

lemma row_mem (t : ℝ) (i : ℕ) :
    MemLp ((Set.Icc 0 t).indicator (row t i)) 2 volume := by
  rw [memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet,
    memLp_two_iff_integrable_sq_norm (row_continuous t i).aestronglyMeasurable]
  exact ((row_continuous t i).norm.pow 2).integrableOn_Icc

def kernel (t : ℝ) (i : ℕ) : K := (row_mem t i).toLp _

lemma kernel_sq (t : ℝ) (i : ℕ) :
    ‖kernel t i‖ ^ 2 = ∫ u in Set.Icc 0 t, ‖row t i u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards [(row_mem t i).coeFn_toLp] with u hu
  rw [kernel, hu, real_inner_self_eq_norm_sq]
  by_cases h : u ∈ Set.Icc 0 t <;> simp [h]

lemma row_sq (t : ℝ) (i : ℕ) (u : ℝ) :
    ‖row t i u‖ ^ 2 = Real.exp (-(t-u)*a i) ^ 2 * ‖B (unitVec ℝ i)‖ ^ 2 := by
  rw [row, norm_smul, mul_pow, Real.norm_of_nonneg (Real.exp_pos _).le]

theorem kernel_summable (t : ℝ) (ht : 0 ≤ t) :
    Summable fun i => ‖kernel t i‖ ^ 2 := by
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => ?_) (HS_B.mul_left t)
  rw [kernel_sq]
  have hh : (∫ _u in Set.Icc 0 t, ‖B (unitVec ℝ i)‖ ^ 2) = t * ‖B (unitVec ℝ i)‖ ^ 2 := by
    simp [Real.volume_real_Icc, max_eq_left ht]
  rw [← hh]
  apply setIntegral_mono_on ((row_continuous t i).norm.pow 2).integrableOn_Icc
    continuous_const.integrableOn_Icc measurableSet_Icc
  intro u hu
  simp only [Pi.pow_apply, row_sq]
  apply mul_le_of_le_one_left (sq_nonneg _)
  exact pow_le_one₀ (Real.exp_pos _).le (decay_le (sub_nonneg.mpr hu.2) i)

def floorVar := Real.exp (-1) ^ 2 * b 0 ^ 2
lemma floorVar_pos : 0 < floorVar := mul_pos (sq_pos_of_pos (Real.exp_pos _))
  (sq_pos_of_pos (b_pos _))

theorem kernel_lower (i : ℕ) :
    floorVar / ((i : ℝ)+1) ≤ ‖kernel (a i)⁻¹ i‖ ^ 2 := by
  have ha := a_pos i
  let c := Real.exp (-1)^2 * ‖B (unitVec ℝ i)‖^2
  rw [kernel_sq]
  calc
    _ ≤ (a i)⁻¹ * c := by
      unfold floorVar c
      have h := mul_le_mul_of_nonneg_left (B_column_lower i)
        (show 0 ≤ (a i)⁻¹ * Real.exp (-1)^2 by positivity)
      convert h using 1 <;> field_simp
    _ = ∫ _u in Set.Icc 0 (a i)⁻¹, c := by
      simp [Real.volume_real_Icc, max_eq_left (inv_pos.mpr ha).le]
    _ ≤ _ := by
      apply setIntegral_mono_on continuous_const.integrableOn_Icc
        ((row_continuous _ i).norm.pow 2).integrableOn_Icc measurableSet_Icc
      intro u hu
      simp only [Pi.pow_apply, row_sq]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      apply pow_le_pow_left₀ (Real.exp_pos _).le
      rw [Real.exp_le_exp]
      nlinarith [inv_mul_cancel₀ ha.ne', mul_nonneg hu.1 ha.le]

end Weiss
