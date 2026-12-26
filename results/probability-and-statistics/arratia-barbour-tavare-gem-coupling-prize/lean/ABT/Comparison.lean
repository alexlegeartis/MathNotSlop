import ABT.Rounding

/-! The per-step discrepancy is absorbed by the drift of H(m)+x. No stopping
time estimate is needed. -/
noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace ABT

def target (t m : ℕ) (x : ℝ) := bias t x + qbar * H m
def margin (t M m : ℕ) (x : ℝ) :=
  2*(M:ℝ) + 2*(t:ℝ) + qbar * H M + 4 * rate t * (H m + x)
def probe (t m : ℕ) (x : ℝ) (s : U) :=
  |x - err m x s| + target t (step m s) (err m x s)

lemma small_error (t : ℕ) {m M : ℕ} (hm : m ≤ M) {x a : ℝ} (hx : 0 ≤ x)
    (lo' : x ≤ a) (hi' : a ≤ budget m x) :
    |a - target t m x| ≤ margin t M m x := by
  have h₁ : (m:ℝ) ≤ M := by exact_mod_cast hm
  have h₂ := mul_le_mul_of_nonneg_left (H_mono hm) qbar_nn
  have h₃ := mul_nonneg qbar_nn (H_nn m)
  have h₄ := mul_nonneg (rate_pos t).le (add_nonneg (H_nn m) hx)
  unfold budget at hi'
  unfold target margin
  rw [abs_sub_le_iff]
  constructor <;> linarith [(bias_bounds t hx).1,(bias_bounds t hx).2,
    Nat.cast_nonneg (α := ℝ) t,Nat.cast_nonneg (α := ℝ) m]

lemma int_probe (t m : ℕ) (x : ℝ) : Integrable (probe t m x) := by
  have hi : Integrable (fun s ↦ actual t m x s + qbar * H (step m s)) :=
    (int_actual t m x).add ((int_H m).const_mul _)
  simpa only [actual,work,add_assoc,probe,target] using hi

lemma probe_error (t : ℕ) {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : 0 ≤ x) :
    |(∫ s, probe t m x s) - target t m x| ≤ 2*x/m + rate t * (x+1) := by
  have eq (s : U) : probe t m x s = actual t m x s + qbar * H (step m s) := by
    simp [probe,actual,work,target,add_assoc]
  simp_rw [eq]
  rw [integral_add (int_actual ..) ((int_H _).const_mul _),integral_const_mul,mean_H hm,target,
    show (∫ s, actual t m x s) + qbar * (H m - 1) - (bias t x + qbar * H m) =
      (∫ s, actual t m x s) - (bias t x + qbar) by ring]
  exact one_step t hm hx

lemma margin_int (t M m : ℕ) (x : ℝ) :
    Integrable (fun s ↦ margin t M (step m s) (err m x s)) :=
  (integrable_const _).add (((int_H m).add (int_err m x)).const_mul _)

lemma compare_step (t : ℕ) {M m : ℕ} (hM : 2 / rate t < M) (hm : M < m)
    {x : ℝ} (hx : 0 ≤ x) {f : U → ℝ} (hf : Integrable f)
    (h : ∀ᵐ s, |f s - probe t m x s| ≤ margin t M (step m s) (err m x s)) :
    |(∫ s, f s) - target t m x| ≤ margin t M m x := by
  have hp := Nat.zero_lt_of_lt hm
  have h' : |(∫ s, f s) - ∫ s, probe t m x s| ≤
      ∫ s, margin t M (step m s) (err m x s) := by
    rw [← integral_sub hf (int_probe t m x)]
    exact abs_integral_le_integral_abs.trans
      (integral_mono_ae (hf.sub (int_probe ..)).abs (margin_int ..) h)
  apply (abs_sub_le _ (∫ s, probe t m x s) _).trans
  apply (add_le_add h' (probe_error t hp hx)).trans
  have ht := rate_pos t
  have h₂ : 2*x/m ≤ rate t * x := by
    have h₁ : 2 / rate t ≤ m := hM.le.trans (Nat.cast_le.mpr hm.le)
    rw [div_le_iff₀ ht] at h₁
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h₁ hx]
  have hi : Integrable (fun s ↦ H (step m s) + err m x s) := (int_H m).add (int_err m x)
  unfold margin
  rw [integral_add (integrable_const _) (hi.const_mul _),integral_const_mul,integral_add
    (int_H m) (int_err m x),mean_H hp,integral_const,probReal_univ,one_smul]
  linarith [mul_le_mul_of_nonneg_left (mean_err m x) ht.le]

lemma natural_bill (m : ℕ) (x : ℝ) (p : Box) :
    bill (some false) m x p =
      |x - err m x p.1| + (|err m x p.1 - finish m x p| + D false (last m p) (finish m x p)) := by
  simp [bill,charge,natural,via,cont,D,add_assoc]

/-- The natural distance must pay at least the initial difference in total masses.
After t blocks the expected continuous remainder is at most (m+x) / 2^t. -/
lemma natural_lower (m : ℕ) {x : ℝ} (hx : 0 ≤ x) : x ≤ D false m x := by
  have h (t : ℕ) : x - (m+x) * (1/2:ℝ)^t ≤ D false m x := by
    induction t generalizing m x with
    | zero =>
      rw [pow_zero,mul_one]
      apply le_trans _ (value_nn (some false) m x)
      linarith [Nat.cast_nonneg (α := ℝ) m]
    | succ t ih =>
      have i : Integrable (fun p ↦ x - ((m:ℝ)+x) * (1/2:ℝ)^t * u p) :=
        (integrable_const x).sub (int_u.const_mul _)
      rw [D, value_eq _ _ hx]
      apply le_trans _ (integral_mono i (int_bill _ _ hx) ?_)
      · rw [integral_sub (integrable_const _) (int_u.const_mul _), integral_const_mul, mean_u,
          integral_const,probReal_univ,one_smul,pow_succ]
        apply le_of_eq; ring
      intro p
      rw [natural_bill]
      have he := finish_nn m hx p
      have ht := ih (last m p) he
      have hb : (last m p:ℝ) + finish m x p ≤ ((m:ℝ)+x) * u p := by
        rw [block_resid, ← mul_assoc]
        exact mul_le_of_le_one_right (mul_nonneg (by positivity) (lo _)) (top _)
      linarith [le_abs_self (x-err m x p.1), le_abs_self (err m x p.1 - finish m x p),
        mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (1/2:ℝ)^t)]
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)
  have hl : Tendsto (fun t ↦ x - (m+x) * (1/2:ℝ)^t) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).sub (ht.const_mul ((m:ℝ)+x))
  exact le_of_tendsto hl (Eventually.of_forall h)

def after (k : ℕ) (y : ℝ) (s : U) :=
  |y - err k y s| + D false (step k s) (err k y s)

lemma after_bounds (k : ℕ) {y : ℝ} (hy : 0 ≤ y) (s : U) :
    y ≤ after k y s ∧ after k y s ≤ budget k y := by
  have h := elo (m := k) hy s
  have l := natural_lower (step k s) h
  have r := value_bound (some false) (step k s) h
  have a := (resid k y s).trans_le (mul_le_of_le_one_right (by positivity) (top _))
  have b : (step k s:ℝ) ≤ k := by exact_mod_cast step_le k s
  change D false (step k s) (err k y s) ≤ _ at r
  unfold budget at r
  unfold after budget
  constructor
  · linarith [le_abs_self (y-err k y s)]
  · rw [abs_eq_max_neg,← max_add_add_right,max_le_iff]
    constructor <;> linarith

theorem compare (t : ℕ) {M : ℕ} (hM : 2 / rate t < M) (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |D false m x - target t m x| ≤ margin t M m x := by
  induction m using Nat.strong_induction_on generalizing x with
  | h m ih =>
    rcases le_or_gt m M with hm|hm
    · exact small_error t hm hx (natural_lower m hx) (value_bound _ _ hx)
    have hpos := Nat.zero_lt_of_lt hm
    have i := int_bill (some false) m hx
    rw [D, value_eq _ _ hx, box_int i]
    apply compare_step t hM hm hx i.integral_prod_left
    filter_upwards [i.prod_right_ae] with a ha
    let k := step m a
    let y := err m x a
    have hy : 0 ≤ y := elo hx _
    have eq (b : U) : bill (some false) m x (a,b) = |x-y| + after k y b := natural_bill ..
    have hi : Integrable (after k y) := by
      have h : Integrable (fun b ↦ bill (some false) m x (a,b) - |x-y|) :=
        ha.sub (integrable_const _)
      simpa only [eq, add_sub_cancel_left] using h
    simp_rw [eq]
    rw [integral_add (integrable_const _) hi,integral_const,probReal_univ,one_smul,probe]
    change |(|x-y| + (∫ b, after k y b)) - (|x-y| + target t k y)| ≤ margin t M k y
    rw [add_sub_add_left_eq_sub]
    rcases le_or_gt k M with hk|hk
    · apply small_error t hk hy
      · simpa using integral_mono (integrable_const y) hi (fun b ↦ (after_bounds k hy b).1)
      · simpa using integral_mono hi (integrable_const (budget k y)) (fun b ↦ (after_bounds k hy b).2)
    · apply compare_step t hM hk hy hi
      refine ae_of_all _ fun b ↦ ?_
      rw [after,probe,add_sub_add_left_eq_sub]
      exact ih _ ((step_le k b).trans_lt (step_lt hpos a)) (elo hy b)

end ABT
