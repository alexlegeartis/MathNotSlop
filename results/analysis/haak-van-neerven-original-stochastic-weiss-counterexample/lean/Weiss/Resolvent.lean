module

public import Weiss.Gaussian
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Resolvents over the nonzero closed right half-plane
The geometric estimate telescopes, without choosing a dyadic shell.
-/

@[expose] public section
noncomputable section
open scoped lp InnerProductSpace
open InnerProductSpace

namespace Weiss

def embed : H →L[ℝ] HC :=
  lp.mapCLM 2 (fun _ => Complex.ofRealLI.toContinuousLinearMap)
    zero_le_one (fun _ => by simp)

@[simp] lemma embed_apply (x : H) (i : ℕ) : embed x i = (x i : ℂ) := rfl

def LC : HC →L[ℂ] HC :=
  diag (fun i => (a i : ℂ)) (C := 1) fun i => by
    rw [Complex.norm_real, Real.norm_of_nonneg (a_pos i).le]; exact a_le i

lemma complexifies (x : H) : LC (embed x) = embed (L x) := by
  ext i
  simp [LC]

abbrev Right := {z : ℂ // z ≠ 0 ∧ 0 ≤ z.re}

lemma right_sector {z : ℂ} {θ : ℝ} (hθ : θ < Real.pi / 2)
    (hz : z ≠ 0) (h : |z.arg| < θ) : z ≠ 0 ∧ 0 ≤ z.re :=
  ⟨hz, Complex.abs_arg_le_pi_div_two_iff.mp (le_of_lt (h.trans hθ))⟩

lemma s_pos (z : Right) : 0 < ‖z.val‖ := norm_pos_iff.mpr z.property.1

lemma den_bound (z : Right) (i : ℕ) :
    ‖z.val‖ ^ 2 + a i ^ 2 ≤ ‖z.val + (a i : ℂ)‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_add, Complex.normSq_ofReal,
      Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  nlinarith [mul_nonneg z.property.2 (a_pos i).le]

lemma den_ge (z : Right) (i : ℕ) :
    ‖z.val‖ ≤ ‖z.val + (a i : ℂ)‖ :=
  le_of_sq_le_sq (by linarith [den_bound z i, sq_nonneg (a i)]) (norm_nonneg _)

lemma den_pos (z : Right) (i : ℕ) : 0 < ‖z.val + (a i : ℂ)‖ :=
  (s_pos z).trans_le (den_ge z i)

def res (z : Right) : HC →L[ℂ] HC :=
  diag (fun i => (z.val + (a i : ℂ))⁻¹) (C := ‖z.val‖⁻¹) fun i => by
    rw [norm_inv]
    simpa only [one_div] using one_div_le_one_div_of_le (s_pos z) (den_ge z i)

theorem resolvent (z : Right) :
    (z.val • ContinuousLinearMap.id ℂ HC + LC) ∘L res z = ContinuousLinearMap.id ℂ HC ∧
    res z ∘L (z.val • ContinuousLinearMap.id ℂ HC + LC) = ContinuousLinearMap.id ℂ HC := by
  have hn (i) : z.val + (a i : ℂ) ≠ 0 := norm_pos_iff.mp (den_pos z i)
  constructor <;> ext x i <;> simp [LC, res, smul_eq_mul] <;> field_simp [hn i]

def scaled (z : Right) : H →L[ℝ] HC :=
  ((z.val.sqrt • res z).restrictScalars ℝ).comp embed

def T (z : Right) : H →L[ℝ] HC := (scaled z).comp B

lemma scaled_apply (z : Right) (x : H) (i : ℕ) :
    scaled z x i = z.val.sqrt * ((z.val + (a i : ℂ))⁻¹ * (x i : ℂ)) := rfl

lemma scaled_sq (z : Right) (x : H) (i : ℕ) :
    ‖scaled z x i‖ ^ 2 = ‖z.val‖ * (x i)^2 / ‖z.val + (a i : ℂ)‖ ^ 2 := by
  have he : z.val.sqrt ^ 2 = z.val := by
    rw [Complex.sqrt, ← Complex.cpow_mul_nat]
    norm_num
  rw [scaled_apply, norm_mul, mul_pow, ← norm_pow, he, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, div_eq_mul_inv]
  ring

def gap (s : ℝ) (i : ℕ) := s / (s + a (i + 1)) - s / (s + a i)

lemma gap_nonneg {s : ℝ} (hs : 0 < s) (i : ℕ) : 0 ≤ gap s i := by
  have ha := a_pos i
  rw [gap, a_succ]
  exact sub_nonneg.mpr (div_le_div_of_nonneg_left hs.le (by positivity) (by linarith))

lemma gap_sum {s : ℝ} (hs : 0 < s) (N : ℕ) : ∑ i ∈ Finset.range N, gap s i ≤ 1 := by
  rw [show gap s = (fun i => s/(s+a (i+1)) - s/(s+a i)) by rfl,
      Finset.sum_range_sub (fun i => s / (s + a i))]
  have h0 := a_pos 0
  exact (sub_le_self _ (by positivity)).trans ((div_le_one (by linarith [a_pos N])).2
    (by linarith [a_pos N]))

lemma telescopes {s d r : ℝ} (hs : 0 < s) (hd : 0 < d) (hr : s^2+d^2 ≤ r^2) :
    s*d/r^2 ≤ 4*(s/(s+d/2)-s/(s+d)) := by
  have h : 0 < r^2 := lt_of_lt_of_le (by positivity) hr
  rw [show 4*(s/(s+d/2)-s/(s+d)) = s*d * 2 / ((s+d/2)*(s+d)) by field_simp; ring]
  rw [div_le_div_iff₀ h (by positivity), mul_assoc (s*d)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith [sq_nonneg (s-d), mul_pos hs hd]

lemma q_point (z : Right) (i : ℕ) :
    ‖scaled z b i‖ ^ 2 ≤ 4 * gap ‖z.val‖ i / ((i : ℝ)+1) := by
  rw [scaled_sq, b_sq, gap, a_succ, ← mul_div_assoc, div_right_comm]
  exact div_le_div_of_nonneg_right
    (telescopes (s_pos z) (a_pos i) (den_bound z i)) (by positivity)

theorem q_bound (z : Right) : ‖scaled z b‖ ^ 2 ≤ 4 := by
  rw [← (squares _).tsum_eq]
  apply Real.tsum_le_of_sum_range_le (fun _ => sq_nonneg _)
  intro N
  calc
    _ ≤ ∑ i ∈ Finset.range N, 4 * gap ‖z.val‖ i :=
      Finset.sum_le_sum fun i _ => (q_point z i).trans
        (div_le_self (mul_nonneg (by norm_num) (gap_nonneg (s_pos z) i)) (by simp))
    _ ≤ 4 := by rw [← Finset.mul_sum]; linarith [gap_sum (s_pos z) N]

lemma diag_point (z : Right) (x : H) (i : ℕ) :
    ‖scaled z (L x) i‖ ^ 2 ≤ a i * ‖x i‖ ^ 2 / 2 := by
  have h := den_bound z i
  have ha := a_pos i
  rw [scaled_sq, L_apply, Real.norm_eq_abs, sq_abs,
    div_le_div_iff₀ (sq_pos_of_pos (den_pos z i)) (by norm_num)]
  have h1 : 2 * ‖z.val‖ * a i ≤ ‖z.val + (a i : ℂ)‖ ^ 2 := by
    nlinarith [sq_nonneg (‖z.val‖ - a i)]
  nlinarith only [mul_le_mul_of_nonneg_left h1 (show 0 ≤ a i * (x i)^2 by positivity)]

lemma diag_norm (z : Right) (x : H) :
    ‖scaled z (L x)‖^2 ≤ (∑' i, a i * ‖x i‖^2) / 2 := by
  have hs : Summable (fun i => a i * ‖x i‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (a_pos i).le (sq_nonneg _))
      (fun i => mul_le_of_le_one_left (sq_nonneg _) (a_le i)) (squares x).summable
  rw [← (squares _).tsum_eq, ← tsum_div_const]
  exact (squares _).summable.tsum_le_tsum (diag_point z x) (hs.div_const _)

theorem T_square (u : HilbertBasis ℕ ℝ H) (z : ℕ → Right) :
    Summable fun k => ‖T (z k) (u k)‖^2 := by
  refine Summable.of_nonneg_of_le (fun k => sq_nonneg _) (fun k => ?_)
    ((weighted_sum u).summable.add ((u.summable_norm_inner_sq b).mul_left 8))
  change ‖scaled (z k) (L (u k) + inner ℝ b (u k) • b)‖^2 ≤ _
  rw [map_add, map_smul, real_inner_comm (u k) b]
  refine (norm_add_bound _ _).trans ?_
  rw [norm_smul, mul_pow]
  nlinarith only [diag_norm (z k) (u k), mul_le_mul_of_nonneg_left (q_bound (z k))
    (sq_nonneg ‖inner ℝ (u k) b‖)]

theorem uniform : UniformGamma T := by
  intro u z Ω _ μ _ X h ind
  exact (gaussian_series_iff h ind _).2 (T_square u z)

end Weiss
