import BarNatan.Examples

/-! Pointwise existence and uniqueness for the extra symmetry condition. -/
noncomputable section
open Real Filter
open scoped Topology
namespace BarNatan

lemma deriv_B_pos (w : ℝ) : 0 < deriv B w := by
  by_cases hw : w = 0
  · rw [hw, deriv_B_zero]; norm_num
  have h₃ : exp w * exp (-w) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have h : w^2 * deriv B w = exp w * (exp (-w) - (-w + 1)) := by
    linear_combination w * B_deriv_identity w - mul_B w - h₃
  apply pos_of_mul_pos_right _ (sq_nonneg w)
  rw [h]
  exact mul_pos (exp_pos _) (sub_pos.mpr (add_one_lt_exp (neg_ne_zero.mpr hw)))

lemma C_neg (z : Plane) : C z < 0 := by
  obtain ⟨x,y⟩ := z
  have hm := strictMono_of_deriv_pos deriv_B_pos
  have he : y * C (x,y) = B x / B (x+y) - 1 := mul_C (x,y)
  rcases lt_trichotomy y 0 with h|h|h
  · have hp : 0 < y * C (x,y) := by
      rw [he]
      exact sub_pos.mpr ((one_lt_div (B_pos _)).mpr (hm (by linarith)))
    exact neg_of_mul_pos_right hp h.le
  · rw [h, C_axis]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (deriv_B_pos _)) (B_pos _)
  · have hn : y * C (x,y) < 0 := by
      rw [he]
      exact sub_neg.mpr ((div_lt_one (B_pos _)).mpr (hm (by linarith)))
    exact neg_of_mul_neg_right hn h.le

def P (u : ℝ) := 1 / B (-u)

lemma analytic_P (u : ℝ) : AnalyticAt ℝ P u :=
  analyticAt_const.fun_div ((analytic_B _).comp analyticAt_id.neg) (B_pos _).ne'

lemma deriv_P_pos (u : ℝ) : 0 < deriv P u := by
  have hd := (hasDerivAt_const u (1:ℝ)).div
    (((analytic_B (-u)).differentiableAt.hasDerivAt).comp u (hasDerivAt_id' u).neg)
    (B_pos _).ne'
  change 0 < deriv ((fun _ : ℝ => (1:ℝ)) / (B ∘ Neg.neg)) u
  rw [hd.deriv]
  simp only [zero_mul, zero_sub, mul_neg, mul_one, one_mul, neg_neg]
  exact div_pos (deriv_B_pos _) (sq_pos_of_pos (B_pos _))

lemma P_bottom : Tendsto P atBot (𝓝 0) := by
  have hb : Tendsto B atTop atTop := by
    apply (tendsto_mul_exp_add_div_pow_atTop 1 (-1) 1 one_pos).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    simp [B_div hx.ne', sub_eq_add_neg]
  unfold P
  simpa [one_div, Function.comp_def] using
    tendsto_inv_atTop_zero.comp (hb.comp tendsto_neg_atBot_atTop)

lemma P_top : Tendsto P atTop atTop := by
  apply tendsto_atTop_mono (f := fun u : ℝ => u) _ tendsto_id
  intro u
  apply (le_div_iff₀ (B_pos _)).mpr
  rw [mul_B_neg]
  linarith [exp_pos (-u)]

/-- Exchange symmetry will require G z u = 1. -/
def G (z : Plane) (u : ℝ) := -C z * P u + -C z.swap * P (u + t z)

lemma deriv_G_pos (z : Plane) (u : ℝ) : 0 < deriv (G z) u := by
  have h₁ := ((analytic_P u).differentiableAt.hasDerivAt).const_mul (-C z)
  have h₂ := (((analytic_P (u+t z)).differentiableAt.hasDerivAt).comp u
    ((hasDerivAt_id' u).add_const (t z))).const_mul (-C z.swap)
  have he : deriv (G z) u =
      -C z * deriv P u + -C z.swap * (deriv P (u + t z) * 1) := (h₁.add h₂).deriv
  rw [he, mul_one]
  exact add_pos (mul_pos (neg_pos.mpr (C_neg _)) (deriv_P_pos _))
    (mul_pos (neg_pos.mpr (C_neg _)) (deriv_P_pos _))

lemma analytic_G (w : Plane × ℝ) :
    AnalyticAt ℝ (fun w : Plane × ℝ => G w.1 w.2) w :=
  let h₁ : AnalyticAt ℝ (fun w : Plane × ℝ => w.1) w := analyticAt_fst
  let h₂ : AnalyticAt ℝ (fun w : Plane × ℝ => w.2) w := analyticAt_snd
  (((analytic_C _).comp h₁).neg.fun_mul ((analytic_P _).comp h₂)).fun_add
    (((analytic_C.flip _).comp h₁).neg.fun_mul
      ((analytic_P _).comp (h₂.fun_add ((analytic_t _).comp h₁))))

theorem unique_scalar (z : Plane) : ∃! u : ℝ, G z u = 1 := by
  have hb : Tendsto (G z) atBot (𝓝 0) := by
    have ht := tendsto_atBot_add_const_right atBot (t z) (tendsto_id (α := ℝ))
    simpa only [mul_zero, add_zero] using ((P_bottom.const_mul (-C z)).add
      ((P_bottom.comp ht).const_mul (-C z.swap)))
  have ht : Tendsto (G z) atTop atTop := by
    have h := tendsto_atTop_add_const_right atTop (t z) (tendsto_id (α := ℝ))
    exact (P_top.const_mul_atTop (neg_pos.mpr (C_neg z))).atTop_add_atTop
      ((P_top.comp h).const_mul_atTop (neg_pos.mpr (C_neg z.swap)))
  have hc : Continuous (G z) := by
    apply continuous_iff_continuousAt.mpr
    intro u
    exact ((analytic_G (z,u)).comp (analyticAt_const.prod analyticAt_id)).continuousAt
  obtain ⟨u,hu⟩ := (hb.eventually (gt_mem_nhds zero_lt_one)).exists
  obtain ⟨v,hv⟩ := (ht.eventually (eventually_ge_atTop 1)).exists
  obtain ⟨r,hr⟩ := intermediate_value_univ u v hc (show (1:ℝ) ∈ Set.Icc _ _ from ⟨hu.le,hv⟩)
  exact ⟨r,hr,fun _ h => (strictMono_of_deriv_pos (deriv_G_pos z)).injective (h.trans hr.symm)⟩

end BarNatan
