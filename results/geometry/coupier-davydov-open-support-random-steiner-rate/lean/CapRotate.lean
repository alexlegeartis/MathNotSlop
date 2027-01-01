import Base
open scoped RealInnerProductSpace
namespace Steiner
noncomputable section
variable {d : ℕ}
def arcVec (a b : E d) (t : ℝ) : E d :=
  Real.cos t • a + Real.sin t • b

theorem arc_unit (a : Sphere d) (b : E d) (hb : ‖b‖ = 1)
    (ho : ⟪(a:E d),b⟫ = 0) (t : ℝ) :
    ‖arcVec a b t‖ = 1 ∧ ⟪(a:E d),arcVec a b t⟫ = Real.cos t := by
  have hr : ⟪b,(a:E d)⟫ = 0 := by rw [real_inner_comm,ho]
  constructor
  · have h : ‖arcVec a b t‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [arcVec,inner_add_left,inner_add_right,real_inner_smul_left,
        real_inner_smul_right,real_inner_self_eq_norm_sq,a.property,hb,ho,hr]
      simp only [norm_smul,a.property,hb,mul_one,Real.norm_eq_abs,sq_abs]
      nlinarith [Real.sin_sq_add_cos_sq t]
    nlinarith [norm_nonneg (arcVec a b t)]
  · simp [arcVec,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,a.property,ho]

theorem arc_step (a u : Sphere d) (b : E d) (hb : ‖b‖ = 1)
    (ho : ⟪(a:E d),b⟫ = 0) (s t : ℝ) (hu : (u:E d) = arcVec a b s) :
    reflect u (reflect a (arcVec a b t)) = arcVec a b (t+2*s) := by
  have hr : ⟪b,(a:E d)⟫ = 0 := by rw [real_inner_comm,ho]
  rw [reflect_formula,reflect_formula,hu]
  simp only [arcVec,inner_sub_right,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_self_eq_norm_sq,a.property,hb,ho,hr,
    Real.cos_add, Real.sin_add, Real.cos_two_mul, Real.sin_two_mul]
  have eqb : Real.sin t * (2 * Real.cos s ^ 2 - 1) + Real.cos t * (2 * Real.sin s * Real.cos s) =
      Real.sin t - 2 * (-Real.cos s * Real.cos t + Real.sin s * Real.sin t) * Real.sin s := by
    rw [show Real.cos s ^ 2 = 1 - Real.sin s ^ 2 by linarith [Real.sin_sq_add_cos_sq s]]
    ring
  rw [eqb]
  module

theorem arc_word (a u : Sphere d) (b : E d) (hb : ‖b‖ = 1)
    (ho : ⟪(a:E d),b⟫ = 0) (s : ℝ) (hu : (u:E d) = arcVec a b s) (m : ℕ) :
    (fun x => reflect u (reflect a x))^[m] (a:E d) = arcVec a b (m * (2*s)) := by
  induction m with
  | zero => simp [arcVec]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, Nat.cast_succ, add_mul, one_mul]
    exact arc_step a u b hb ho s _ hu
end
end Steiner
