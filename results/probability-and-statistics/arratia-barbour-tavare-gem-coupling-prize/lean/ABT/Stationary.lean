import ABT.Bias

/-! The expectation of the one-step increment under the stationary law is exactly E|Q|. -/
noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace ABT

lemma complement (x : ℝ) :
    (∫ p, |x - affine x p|) = ∫ p, |x * u p - v p| := by
  have h₁ : Integrable (fun p ↦ |x - affine x p|) :=
    ((integrable_const x).sub (int_affine x)).abs
  have h₂ : Integrable (fun p ↦ |x*u p - v p|) :=
    ((int_u.const_mul x).sub int_v).abs
  let f := fun y : ℝ ↦ ∫ z : U, |x*y - z|
  rw [box_int h₁,box_int h₂]
  calc
    _ = (∫ y : U, f (1-y)) := by
      apply integral_congr_ae
      refine ae_of_all _ fun y ↦ integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      change |x - (x*(y:ℝ) + (z:ℝ))| = |x*(1-(y:ℝ)) - z|
      congr 1; ring
    _ = (∫ y : U, f y) := by
      rw [intU (fun y ↦ f (1-y)),intU f,intervalIntegral.integral_comp_sub_left]
      simp

lemma int_affine_Y : Integrable (fun z : Box × Ω ↦ affine (Y z.2) z.1) := by
  have h : Integrable (fun z : Box × Ω ↦ Y z.2 * u z.1) := by
    rw [show (fun z : Box × Ω ↦ Y z.2 * u z.1) = (fun z ↦ u z.1 * Y z.2)
      from funext fun z ↦ mul_comm _ _]
    exact int_u.mul_prod int_Y
  exact h.add (int_v.comp_fst _)

lemma prod_mean {f : Box × Ω → ℝ} (h : Integrable f) :
    (∫ z, f z) = ∫ p, ∫ w, f (p,w) := integral_prod _ h

lemma prod_sym {f : Box × Ω → ℝ} (h : Integrable f) :
    (∫ z, f z) = ∫ w, ∫ p, f (p,w) := integral_prod_symm _ h

lemma stationary (t : ℕ) : (∫ z : Box × Ω, bias t (affine (Y z.2) z.1)) =
    ∫ w, bias t (Y w) := by
  rw [prod_mean ((bias_lip t).integrable int_affine_Y),
    fold_tape ((bias_lip t).integrable int_Y)]
  apply integral_congr_ae
  refine ae_of_all _ fun p ↦ integral_congr_ae ?_
  filter_upwards [Y_push p] with w hw using congrArg (bias t) hw.symm

lemma stationary_cost :
    (∫ z : Box × Ω, |Y z.2 - affine (Y z.2) z.1|) = qbar := by
  have i : Integrable (fun z : Box × Ω ↦ |Y z.2 - affine (Y z.2) z.1|) :=
    ((int_Y.comp_snd volume).sub int_affine_Y).abs
  rw [prod_sym i,qbar,
    ← prepend_preserving.integral_comp prepend_emb (fun w ↦ |Q w|),
    prod_sym (f := fun z ↦ |Q (prepend z)|) (prepend_preserving.integrable_comp_of_integrable int_Q.abs)]
  exact integral_congr_ae (ae_of_all _ fun w ↦ complement (Y w))

lemma int_inc_Y (t : ℕ) : Integrable (fun w ↦ inc t (Y w)) :=
  ((bias_lip (t+1)).integrable int_Y).sub ((bias_lip t).integrable int_Y)

lemma stationary_increment (t : ℕ) : (∫ w, inc t (Y w)) = qbar := by
  have i : Integrable (fun z : Box × Ω ↦ |Y z.2 - affine (Y z.2) z.1|) :=
    ((int_Y.comp_snd volume).sub int_affine_Y).abs
  have j := (bias_lip t).integrable int_affine_Y
  have h : Integrable (fun z : Box × Ω ↦ ideal (bias t) (Y z.2) z.1) := i.add j
  have eq : (∫ w, bias (t+1) (Y w)) = qbar + ∫ w, bias t (Y w) := by
    change (∫ w : Ω, ∫ p : Box, ideal (bias t) (Y w) p) = _
    rw [← prod_sym h]
    unfold ideal
    rw [integral_add i j,stationary_cost,stationary]
  unfold inc
  rw [integral_sub ((bias_lip (t+1)).integrable int_Y) ((bias_lip t).integrable int_Y),eq]
  ring

theorem inc_approx (t : ℕ) {x : ℝ} (hx : 0 ≤ x) : |inc t x - qbar| ≤ rate t * (x+1) := by
  calc
    _ = |∫ w, inc t x - inc t (Y w)| := by
      rw [integral_sub (integrable_const _) (int_inc_Y t), stationary_increment]
      simp
    _ ≤ ∫ w, |inc t x - inc t (Y w)| := abs_integral_le_integral_abs
    _ ≤ ∫ w, rate t * (x + Y w) := by
      refine integral_mono ((integrable_const _).sub (int_inc_Y _)).abs
        (((integrable_const _).add int_Y).const_mul _) (fun w ↦ (inc_lip t x (Y w)).trans ?_)
      exact mul_le_mul_of_nonneg_left (abs_sub_le_iff.mpr
        ⟨by linarith [Y_nn w],by linarith⟩) (rate_pos _).le
    _ = _ := by
      rw [integral_const_mul,integral_add (integrable_const _) int_Y, mean_Y]
      simp

end ABT
