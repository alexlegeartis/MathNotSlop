import PacketBounds
open scoped ENNReal NNReal Topology BigOperators
open MeasureTheory Filter Set
namespace BCI
noncomputable section
private theorem abs_tsum_le_tsum_abs_local {v : ℕ → ℝ} (h : Summable (fun k => |v k|)) : |∑' k, v k| ≤ ∑' k, |v k| := by
  simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (show Summable (fun k => ‖v k‖) by simpa only [Real.norm_eq_abs] using h)
def f (β b : ℝ) (k : ℕ) (x : ℝ) : ℝ := packet (A k) (R β b k) (w k) (c β b k) x
def u (β b t : ℝ) (k : ℕ) (x : ℝ) : ℝ := evolved (A k) (R β b k) (w k) (c β b k) t x
def g (β b : ℝ) (x : ℝ) : ℝ := ∑' k, f β b k x
def U (β b t : ℝ) (x : ℝ) : ℝ := ∑' k, u β b t k x
theorem f_bound (β b : ℝ) (k : ℕ) (x : ℝ) : |f β b k x| ≤ A k :=
  packet_abs (A_pos k).le
theorem u_bound (β b t : ℝ) (ht : 0 ≤ t) (k : ℕ) (x : ℝ) : |u β b t k x| ≤ A k :=
  evolved_abs (A_pos k).le ht
theorem f_summable (β b x : ℝ) : Summable (fun k => f β b k x) :=
  Summable.of_norm_bounded A_sum (fun k => by simpa [Real.norm_eq_abs] using f_bound β b k x)
theorem u_summable (β b t x : ℝ) (ht : 0 ≤ t) : Summable (fun k => u β b t k x) :=
  Summable.of_norm_bounded A_sum (fun k => by simpa [Real.norm_eq_abs] using u_bound β b t ht k x)
theorem continuous_f (β b : ℝ) (k : ℕ) : Continuous (f β b k) := by
  unfold f packet
  fun_prop
theorem continuous_u (β b t : ℝ) (k : ℕ) : Continuous (u β b t k) := by
  unfold u evolved
  fun_prop
theorem continuous_g (β b : ℝ) : Continuous (g β b) := by
  unfold g
  exact continuous_tsum (fun k => continuous_f β b k) A_sum
    (fun k x => by simpa [Real.norm_eq_abs] using f_bound β b k x)
theorem continuous_U (β b t : ℝ) (ht : 0 ≤ t) : Continuous (U β b t) := by
  unfold U
  exact continuous_tsum (fun k => continuous_u β b t k) A_sum
    (fun k x => by simpa [Real.norm_eq_abs] using u_bound β b t ht k x)
theorem g_bounded (β b : ℝ) : ∀ x, |g β b x| ≤ ∑' k, A k := by
  intro x
  unfold g
  exact (abs_tsum_le_tsum_abs_local (f_summable β b x).abs).trans
    ((f_summable β b x).abs.tsum_le_tsum (fun k => f_bound β b k x) A_sum)
theorem sum_interference {β b t : ℝ} (hβ : 0 < β) (hb : 0 ≤ b)
    (ht : 0 ≤ t) (htβ : t ≤ β) {j : ℕ} {x : ℝ}
    (hx : |x - c β b j| ≤ R β b j) :
    |U β b t x - u β b t j x| ≤ height β t j/4 := by
  let v : ℕ → ℝ := fun k => if k=j then 0 else u β b t k x
  have hvs : Summable v := Summable.of_norm_bounded A_sum (fun k => by
    by_cases h : k=j
    · simpa [v,h] using (A_pos j).le
    · simpa [v,h,Real.norm_eq_abs] using u_bound β b t ht k x)
  have heq : U β b t x - u β b t j x = ∑' k, v k := by
    have hf : (fun k => u β b t k x) = fun k => v k + (if k=j then u β b t j x else 0) := by
      funext k; by_cases h : k=j <;> simp [v,h]
    unfold U
    rw [hf, hvs.tsum_add (hasSum_ite_eq j (u β b t j x)).summable]
    rw [tsum_ite_eq]; ring
  rw [heq]
  have hεs : Summable (epsilon β j) := by
    unfold epsilon
    simpa only [mul_assoc, mul_comm, mul_left_comm] using
      (weight_sum.mul_left (K β/4 * target β j))
  refine (abs_tsum_le_tsum_abs_local hvs.abs).trans ?_
  refine (hvs.abs.tsum_le_tsum (fun k => ?_) hεs).trans ?_
  · by_cases h : k=j
    · simpa [v,h] using (epsilon_pos hβ j k).le
    · simpa [v,h,u] using evolved_interference hβ hb ht htβ (Ne.symm h) hx
  · have heps : ∑' k, epsilon β j k = (K β/4)*target β j := by
      unfold epsilon
      simp_rw [mul_right_comm (K β/4), tsum_mul_left, weight_tsum, mul_one]
    rw [heps]
    unfold target height
    have hh : Real.exp (-β*w j^2) ≤ Real.exp (-t*w j^2) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (neg_le_neg htβ) (sq_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left hh (show 0 ≤ K β/4*A j by positivity [K_pos hβ,A_pos j])
    convert hmul using 1 <;> ring
theorem U_lower {β b t : ℝ} (hβ : 0 < β) (hb : 0 ≤ b)
    (ht : 0 ≤ t) (htβ : t ≤ β) (j : ℕ) {x : ℝ}
    (hx : |x-c β b j| ≤ R β b j)
    (hcos : 1/2 ≤ |Real.cos (w j*(x-c β b j)/q (R β b j) t)|) :
    height β t j/4 ≤ |U β b t x| := by
  have h1 := sum_interference hβ hb ht htβ hx
  have h2 := main_lower hβ hb ht htβ j hx hcos
  have h3 : |u β b t j x| ≤ |U β b t x| + |U β b t x-u β b t j x| := by
    calc
      _ = |U β b t x - (U β b t x-u β b t j x)| := by congr 1; ring
      _ ≤ _ := by simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (U β b t x) (-(U β b t x-u β b t j x))
  change height β t j/2 ≤ |u β b t j x| at h2
  linarith only [h1,h2,h3]
end
end BCI
