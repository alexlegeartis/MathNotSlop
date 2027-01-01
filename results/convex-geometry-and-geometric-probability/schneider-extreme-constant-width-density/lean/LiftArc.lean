import Mathlib.Analysis.Calculus.Deriv.Inv
import Track
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FieldSimp
namespace CW
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem liftArc (l m : E →ₗ[ℝ] ℝ) (X : ℝ → E) (hs : ContDiff ℝ 2 X)
    (hl : ∀ t, l (X t) = 1) (hm : ∀ t, m (X t) = t)
    (a b : ℝ) (hab : a < b) :
    ∃ A : Arc E, A.L = b-a ∧ ∀ t, A.u (t-a) = ‖X t‖⁻¹ • X t := by
  have nz (t : ℝ) : X t ≠ 0 := fun h => by simpa [h] using (hl t).symm
  have pos (t : ℝ) := norm_pos_iff.mpr (nz t)
  let u := fun t => ‖X (t+a)‖⁻¹ • X (t+a)
  have us : ContDiff ℝ 2 u := by
    have d : ContDiff ℝ 2 (fun t : ℝ => X (t+a)) :=
      hs.comp (contDiff_id.add contDiff_const)
    exact ((d.norm ℝ (fun t => nz _)).inv (fun t => (pos _).ne')).smul d
  have ul (t : ℝ) : 0 < l (u t) := by
    simp only [u,map_smul,hl,smul_eq_mul,mul_one]
    exact inv_pos.mpr (pos _)
  let F := fun x : E => m x / l x - a
  have idF : F ∘ u = id := by
    funext t
    simp only [Function.comp_apply,F,u,map_smul,hl,hm,smul_eq_mul,mul_one,id_eq]
    rw [mul_div_cancel_left₀ _ (inv_ne_zero (pos (t+a)).ne'),add_sub_cancel_right]
  have reg (t : ℝ) : deriv u t ≠ 0 := by
    intro h
    have du := (us.differentiable (by decide) t).hasDerivAt
    rw [h] at du
    have dl : HasDerivAt (fun t=>l (u t)) 0 t := by
      have H := l.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t du
      rw [map_zero] at H
      exact H
    have dm : HasDerivAt (fun t=>m (u t)) 0 t := by
      have H := m.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t du
      rw [map_zero] at H
      exact H
    have hd := (dm.fun_div dl (ul t).ne').sub_const a
    simp only [zero_mul,mul_zero,sub_self,zero_div] at hd
    change HasDerivAt (F ∘ u) 0 t at hd
    rw [idF] at hd
    exact zero_ne_one (hd.unique (hasDerivAt_id t))
  refine ⟨⟨u,?_,us,reg,Function.LeftInverse.injective (f := u) (g := F)
    (fun t => congrFun idF t),?_,b-a,sub_pos.mpr hab⟩,rfl,?_⟩
  · intro t
    simp only [u,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (pos (t+a)))]
    exact inv_mul_cancel₀ (pos _).ne'
  · intro t s h
    have ht := ul t
    rw [h,map_neg] at ht
    exact (not_lt_of_ge (neg_nonpos.mpr (ul s).le)) ht
  · intro t
    change u (t-a) = _
    simp only [u,sub_add_cancel]
end CW
