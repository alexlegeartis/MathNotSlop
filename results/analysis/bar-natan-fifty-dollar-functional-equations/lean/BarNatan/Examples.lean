import BarNatan.Family

/-! The constant terms, nonuniqueness and failure of the extra exchange relation. -/
noncomputable section
open Real Filter
open scoped Topology
namespace BarNatan

def Exchange (a b : Fn) : Prop := ∀ z, b z = 1/2 + a z.swap
def Initial (a b : Fn) : Prop := a (0,0) = -1/4 ∧ b (0,0) = 1/4

lemma deriv_B_zero : deriv B 0 = 1/2 := by
  have hd := (analytic_B 0).differentiableAt.hasDerivAt
  have he : HasDerivAt (fun w : ℝ => exp (-w)) (-1) 0 := by
    simpa using (hasDerivAt_exp (- (0:ℝ))).comp 0 (hasDerivAt_id' (0:ℝ)).neg
  have h : HasDerivAt (fun w : ℝ => B (-w)) (deriv B 0 * -1) 0 := by
    exact ((show HasDerivAt B (deriv B 0) (-(0:ℝ)) by simpa using hd).comp 0
      (hasDerivAt_id' (0:ℝ)).neg)
  have hd' := he.mul hd
  have hh : (fun w : ℝ => B (-w)) = (fun w => exp (-w)) * B := funext B_neg
  rw [hh] at h
  have hu := h.unique hd'
  simp only [B_zero, neg_zero, exp_zero] at hu
  linarith

lemma B_deriv_identity (w : ℝ) : 1 * B w + w * deriv B w = exp w := by
  have h₁ := (hasDerivAt_id' w).mul (analytic_B w).differentiableAt.hasDerivAt
  have h₂ := (hasDerivAt_exp w).sub_const 1
  exact h₁.unique (h₂.congr_of_eventuallyEq (Eventually.of_forall mul_B))

lemma C_axis (x : ℝ) : C (x,0) = -deriv B x / B x := by
  change dslope (fun y => B x / B (x+y)) 0 0 = _
  rw [dslope_same]
  have hd := ((analytic_B (x+0)).differentiableAt.hasDerivAt).comp 0
    ((hasDerivAt_id' (0:ℝ)).const_add x)
  have h := (hasDerivAt_const (0:ℝ) (B x)).div hd (B_pos _).ne'
  change deriv ((fun _ : ℝ => B x) / (B ∘ fun y => x + y)) 0 = _
  rw [h.deriv]
  simp only [Function.comp_apply, add_zero, zero_mul, zero_sub, mul_one]
  have := (B_pos x).ne'
  field_simp

@[simp] lemma C_zero : C (0,0) = -1/2 := by rw [C_axis, deriv_B_zero, B_zero]; ring

lemma family_diff (k : Fn) (z : Plane) : f12 k z - f21 k z = C z / B (-U k z) := by
  unfold f21
  ring

lemma initial_family {k : Fn} (hk : Analytic k) (h0 : k (0,0) = 0) :
    Initial (f12 k) (f21 k) := by
  have ht : Tendsto (fun r : ℝ => (r,r)) (𝓝[≠] 0) (𝓝 (0,0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.prodMk continuous_id).continuousAt
  have ha := (analytic_f12 hk (0,0)).continuousAt.tendsto.comp ht
  have hb := (analytic_f21 hk (0,0)).continuousAt.tendsto.comp ht
  have hsum : f12 k (0,0) + f21 k (0,0) = 2 * k (0,0) := by
    apply tendsto_nhds_unique_of_eventuallyEq (ha.add hb)
      (((hk (0,0)).continuousAt.tendsto.comp ht).const_mul 2)
    filter_upwards [self_mem_nhdsWithin] with r hr
    apply mul_left_cancel₀ (show r ≠ 0 from hr)
    have hw := weight_family k (r,r)
    simp [U, s, t, weight] at hw
    simp only [Function.comp_apply]
    linear_combination hw
  rw [h0] at hsum
  have hd := family_diff k (0,0)
  simp [U, s, t] at hd
  exact ⟨by linarith, by linarith⟩

lemma analytic_zero : Analytic (0 : Fn) := fun _ => analyticAt_const
lemma symmetric_zero : Symmetric (0 : Fn) := fun _ => rfl

theorem elementary_solution : Solution (f12 0) (f21 0) := family_solution analytic_zero symmetric_zero

/-- At (2,2) the inequality is immediate from A > 0. -/
theorem diagonal_gap : f21 0 (2,2) < 1/2 + f12 0 (2,2) := by
  have h := family_diff 0 (2,2)
  have hc := mul_C (2,2)
  have ha : 0 < A 2 2 := div_pos (B_pos _) (B_pos _)
  simp [U, s, t] at h
  dsimp at hc
  linarith

theorem not_exchange : ¬ Exchange (f12 0) (f21 0) :=
  fun he => diagonal_gap.ne (he (2,2))

/-- Despite the diagonal being singular, failure occurs densely where every
printed fraction and every transposed fraction is ordinarily defined. -/
theorem dense_failure :
    Dense {z | Regular (f12 0) (f21 0) z ∧ f21 0 z ≠ 1/2 + f12 0 z.swap} := by
  have ha := elementary_solution.left.flip
  have hb := elementary_solution.right
  have hd : Analytic (fun z => f21 0 z - (1/2 + f12 0 z.swap)) :=
    fun z => (hb z).fun_sub (analyticAt_const.fun_add (ha z))
  have he := dense_ne hd (w := (2,2)) (sub_ne_zero.mpr diagonal_gap.ne)
  have h := elementary_solution.dense.inter_of_isOpen_right he
    (isOpen_ne_fun hd.cont continuous_const)
  simpa only [Set.inter_def, Set.mem_setOf_eq, sub_ne_zero] using h

/-- All these solutions have the two displayed initial values. -/
def perturb (η : ℝ) (z : Plane) := η * s z

lemma analytic_perturb (η : ℝ) : Analytic (perturb η) :=
  fun z => analyticAt_const.fun_mul (analytic_s z)

theorem same_constants (η : ℝ) : Solution (f12 (perturb η)) (f21 (perturb η)) ∧
    Initial (f12 (perturb η)) (f21 (perturb η)) :=
  ⟨family_solution (analytic_perturb η) (by intro z; simp [perturb]),
    initial_family (analytic_perturb η) (by simp [perturb, s])⟩

theorem distinct : Function.Injective (fun η => (f12 (perturb η), f21 (perturb η))) := by
  intro η θ he
  have e := congrArg (fun p : Fn × Fn => parameter p.1 p.2) he
  dsimp only at e
  rw [parameter_family (analytic_perturb η), parameter_family (analytic_perturb θ)] at e
  simpa [perturb, s] using congrFun e (1,0)

end BarNatan
