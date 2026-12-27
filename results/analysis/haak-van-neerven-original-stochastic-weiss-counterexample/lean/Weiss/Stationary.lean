module

public import Weiss.Convolution
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A bounded test against arbitrary stationary laws
The harmonic averages tend pointwise to zero on ℓ². Stationarity would
bound all their expectations away from zero. No moment of the initial law
and no independence of the output coordinates is assumed.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace

namespace Weiss

def freq (i : ℕ) := Real.sqrt ((i : ℝ) + 1)
lemma freq_sq (i : ℕ) : freq i ^ 2 = (i : ℝ)+1 := Real.sq_sqrt (by positivity)

def loss (i : ℕ) (x : H) := 1 - Real.cos (freq i * coord i x)

lemma loss_cont (i : ℕ) : Continuous (loss i) := by unfold loss; fun_prop

lemma loss_nonneg (i : ℕ) (x : H) : 0 ≤ loss i x :=
  sub_nonneg.mpr (Real.cos_le_one _)

lemma loss_le (i : ℕ) (x : H) : loss i x ≤ 2 := by
  unfold loss
  linarith [(abs_le.mp (Real.abs_cos_le_one (freq i * coord i x))).1]

lemma loss_weighted (i : ℕ) (x : H) : loss i x / (i+1 : ℝ) ≤ ‖x i‖ ^ 2 := by
  rw [div_le_iff₀ (by positivity), Real.norm_eq_abs, sq_abs]
  have h := Real.one_sub_sq_div_two_le_cos (x := freq i * x i)
  rw [mul_pow, freq_sq] at h
  unfold loss
  rw [coord_apply]
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ i+1 by positivity) (sq_nonneg (x i))]

def weight (N : ℕ) := ∑ i ∈ Finset.range N, 1 / (i+1 : ℝ)

lemma weight_pos (N : ℕ) (hN : 0 < N) : 0 < weight N :=
  Finset.sum_pos (fun _ _ => by positivity) ⟨0, Finset.mem_range.mpr hN⟩

def test (N : ℕ) (x : H) :=
  (∑ i ∈ Finset.range N, loss i x / (i+1 : ℝ)) / weight N

lemma test_nonneg (N : ℕ) (x : H) : 0 ≤ test N x := by
  exact div_nonneg (Finset.sum_nonneg fun i _ => div_nonneg (loss_nonneg i x) (by positivity))
    (Finset.sum_nonneg fun _ _ => by positivity)

lemma test_le (N : ℕ) (x : H) : ‖test N x‖ ≤ 2 := by
  rw [Real.norm_of_nonneg (test_nonneg _ _)]
  obtain rfl | h := eq_zero_or_pos N
  · simp [test]
  rw [test, div_le_iff₀ (weight_pos N h), weight, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_right (loss_le i x) (by positivity)

lemma test_zero (x : H) : Tendsto (fun N => test N x) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (Real.tendsto_sum_range_one_div_nat_succ_atTop.const_div_atTop (‖x‖^2))
    (fun N => test_nonneg N x) (fun N => ?_)
  refine div_le_div_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => by positivity)
  refine (Finset.sum_le_sum (fun i _ => loss_weighted i x)).trans ?_
  exact ((squares x).summable.sum_le_tsum _ (fun _ _ => sq_nonneg _)).trans_eq (squares x).tsum_eq

variable {μ : Measure H}

lemma test_expectation [IsProbabilityMeasure μ] :
    Tendsto (fun N => ∫ x, test N x ∂μ) atTop (𝓝 0) := by
  have hm (N : ℕ) : Continuous (test N) := by
    unfold test
    exact (continuous_finsetSum _ (fun i _ => (loss_cont i).div_const _)).div_const _
  simpa using tendsto_integral_of_dominated_convergence (μ := μ) (F := test) (f := fun _ => 0)
    (fun _ => (2 : ℝ)) (fun N => (hm N).aestronglyMeasurable) (integrable_const _)
    (fun N => ae_of_all _ (test_le N)) (ae_of_all _ test_zero)

lemma expected_loss [IsProbabilityMeasure μ] (i : ℕ) :
    (∫ x, loss i x ∂μ) = 1 - (charFun (μ.map (coord i)) (freq i)).re := by
  let f := fun x : H => Complex.exp (((freq i * coord i x : ℝ) : ℂ) * Complex.I)
  have hi : Integrable f μ := by
    apply Integrable.of_bound (by unfold f; fun_prop) 1
    exact ae_of_all _ fun x => (Complex.norm_exp_ofReal_mul_I _).le
  have re (x) : Complex.reCLM (f x) = Real.cos (freq i * coord i x) :=
    Complex.exp_ofReal_mul_I_re _
  have hc : charFun (μ.map (coord i)) (freq i) = ∫ x, f x ∂μ := by
    rw [charFun_apply_real, integral_map (coord i).measurable.aemeasurable (by fun_prop)]
    simp only [f, Complex.ofReal_mul]
  have h1 : Integrable (fun x => Complex.reCLM (f x)) μ :=
    Complex.reCLM.integrable_comp hi
  simp only [loss, ← re]
  rw [integral_sub (integrable_const _) h1, Complex.reCLM.integral_comp_comm hi, hc]
  simp

lemma stationary_loss (hμ : Invariant μ) (i : ℕ) :
    1 - Real.exp (-floorVar / 2) ≤ ∫ x, loss i x ∂μ := by
  obtain ⟨hm, Ω, mΩ, P, hP, W, Y, hy, h⟩ := hμ
  have ht := (inv_pos.mpr (a_pos i)).le
  rw [expected_loss, sub_le_sub_iff_left]
  apply (Complex.re_le_norm _).trans
  have he := transition_cf μ W hy _ ht i (freq i)
  rw [h _ ht] at he
  rw [he, norm_mul]
  have hm' : IsProbabilityMeasure (μ.map (coord i ∘ S (a i)⁻¹)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 hm
  refine (mul_le_of_le_one_left (norm_nonneg _) (norm_charFun_le_one _)).trans ?_
  rw [gaussCF, Complex.norm_exp, Complex.ofReal_re, freq_sq, Real.exp_le_exp]
  have hv := (div_le_iff₀ (by positivity)).mp (kernel_lower i)
  linarith

theorem no_invariant : ¬ ∃ μ : Measure H, Invariant μ := by
  rintro ⟨μ, h⟩
  have hm := h.1
  have hp : 0 < 1 - Real.exp (-floorVar / 2) := by
    rw [sub_pos, Real.exp_lt_one_iff]
    linarith [floorVar_pos]
  apply hp.not_ge
  apply ge_of_tendsto (test_expectation (μ := μ))
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hi (i) : Integrable (loss i) μ := Integrable.of_bound (loss_cont i).aestronglyMeasurable
    2 (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (loss_nonneg _ _)]; exact loss_le i x)
  unfold test
  rw [integral_div, integral_finsetSum _ (fun i _ => (hi i).div_const ((i : ℝ)+1)),
    le_div_iff₀ (weight_pos N hN), weight, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [integral_div, ← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_right (stationary_loss h i) (by positivity)

end Weiss
