import Separation
open scoped ENNReal NNReal Topology BigOperators
open MeasureTheory Filter Set
namespace BCI
noncomputable section
theorem sqrt_q_one {r t : ℝ} (ht : 0 ≤ t) : 1 ≤ Real.sqrt (q r t) := by
  simpa using Real.sqrt_le_sqrt (q_one (r := r) ht)
theorem q_upper {r t β : ℝ} (hr : 1 ≤ r) (ht : 0 ≤ t) (htβ : t ≤ β) :
    q r t ≤ 1+4*β := by
  have hr2 : 1 ≤ r^2 := by nlinarith only [hr, sq_nonneg (r-1)]
  have hdiv : 4*t/r^2 ≤ 4*t := div_le_self (by positivity) hr2
  unfold q
  linarith
theorem evolved_abs_env {a r ω c t x : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    |evolved a r ω c t x| ≤ a * Real.exp (-(x-c)^2/(r^2*q r t)) := by
  have hq := q_pos (r := r) ht
  have hs := sqrt_q_one (r := r) ht
  have hd : a/Real.sqrt (q r t) ≤ a := div_le_self ha hs
  have he : Real.exp (-t*ω^2/q r t - (x-c)^2/(r^2*q r t)) ≤
      Real.exp (-(x-c)^2/(r^2*q r t)) := by
    apply Real.exp_le_exp.mpr
    have hh : 0 ≤ t*ω^2/q r t := by positivity
    rw [neg_mul, neg_div, neg_div]
    linarith only [hh]
  unfold evolved
  rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ a/Real.sqrt (q r t) by positivity),
    abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ a/Real.sqrt (q r t)*Real.exp (-t*ω^2/q r t-(x-c)^2/(r^2*q r t))*1 :=
      mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
    _ ≤ _ := by rw [mul_one]; exact mul_le_mul hd he (Real.exp_nonneg _) ha
theorem evolved_abs {a r ω c t x : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    |evolved a r ω c t x| ≤ a := by
  refine (evolved_abs_env ha ht).trans ?_
  apply mul_le_of_le_one_right ha
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
    (mul_nonneg (sq_nonneg _) (q_pos ht).le)
theorem evolved_interference {β b t : ℝ} (hβ : 0 < β) (hb : 0 ≤ b)
    (ht : 0 ≤ t) (htβ : t ≤ β) {j k : ℕ} (hjk : j ≠ k)
    {x : ℝ} (hx : |x - c β b j| ≤ R β b j) :
    |evolved (A k) (R β b k) (w k) (c β b k) t x| ≤ epsilon β j k := by
  have hr := R_pos β b k
  refine (evolved_abs_env (A_pos k).le ht).trans ?_
  refine le_trans ?_ (interference_gauss hβ hjk hx)
  apply mul_le_mul_of_nonneg_left _ (A_pos k).le
  apply Real.exp_le_exp.mpr
  have heq : R β b k ^ 2 * q (R β b k) t = R β b k ^ 2 + 4*t := by
    unfold q; field_simp
  rw [heq, neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
def height (β t : ℝ) (j : ℕ) : ℝ := K β * A j * Real.exp (-t*w j^2)
theorem height_pos {β : ℝ} (hβ : 0 < β) (t : ℝ) (j : ℕ) : 0 < height β t j :=
  by unfold height; positivity [K_pos hβ, A_pos j]
theorem own_height {β b t : ℝ} (hβ : 0 < β) (hb : 0 ≤ b)
    (ht : 0 ≤ t) (htβ : t ≤ β) (j : ℕ) {x : ℝ}
    (hx : |x - c β b j| ≤ R β b j) :
    height β t j ≤ A j / Real.sqrt (q (R β b j) t) *
      Real.exp (-t*w j^2/q (R β b j) t - (x-c β b j)^2/(R β b j^2*q (R β b j) t)) := by
  let r := R β b j
  let Q := q r t
  have hr := R_pos β b j
  have hQ : 1 ≤ Q := q_one ht
  have hQpos : 0 < Q := q_pos ht
  have hsQ : Real.sqrt Q ≤ Real.sqrt (1+4*β) :=
    Real.sqrt_le_sqrt (q_upper (R_one hβ.le hb j) ht htβ)
  have hc : A j/Real.sqrt (1+4*β) ≤ A j/Real.sqrt Q :=
    div_le_div_of_nonneg_left (A_pos j).le (by positivity) hsQ
  have hsq : (x-c β b j)^2 ≤ r^2 := by
    have h := sq_le_sq' (show -r ≤ x-c β b j by
      have hh := neg_le_abs (x-c β b j); linarith) ((le_abs_self _).trans hx)
    exact h
  have hdist : (x-c β b j)^2/(r^2*Q) ≤ 1 := (div_le_one (by positivity)).2
    (hsq.trans (le_mul_of_one_le_right (sq_nonneg _) hQ))
  have hfreq : t*w j^2/Q ≤ t*w j^2 := div_le_self (by positivity) hQ
  have he : Real.exp (-1-t*w j^2) ≤
      Real.exp (-t*w j^2/Q - (x-c β b j)^2/(r^2*Q)) := Real.exp_le_exp.mpr (by rw [neg_mul, neg_div]; linarith only [hfreq, hdist])
  change height β t j ≤ A j/Real.sqrt Q * _
  have hid : height β t j = A j/Real.sqrt (1+4*β) * Real.exp (-1-t*w j^2) := by
    unfold height K
    rw [show -1-t*w j^2 = (-1)+(-t*w j^2) by ring, Real.exp_add]
    ring
  rw [hid]
  exact mul_le_mul hc he (Real.exp_nonneg _) (by positivity [A_pos j])
theorem main_lower {β b t : ℝ} (hβ : 0 < β) (hb : 0 ≤ b)
    (ht : 0 ≤ t) (htβ : t ≤ β) (j : ℕ) {x : ℝ}
    (hx : |x - c β b j| ≤ R β b j)
    (hcos : 1/2 ≤ |Real.cos (w j*(x-c β b j)/q (R β b j) t)|) :
    height β t j / 2 ≤ |evolved (A j) (R β b j) (w j) (c β b j) t x| := by
  unfold evolved
  rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ A j/Real.sqrt (q (R β b j) t) by positivity [A_pos j]),
    abs_of_pos (Real.exp_pos _)]
  rw [div_eq_mul_inv]
  exact mul_le_mul (own_height hβ hb ht htβ j hx) (by simpa using hcos)
    (by norm_num) (by positivity [A_pos j])
end
end BCI
