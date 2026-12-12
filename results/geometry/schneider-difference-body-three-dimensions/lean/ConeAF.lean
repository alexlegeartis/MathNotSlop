import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SchneiderThree
section
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem cone_bound_from_mixed_AF
    (B : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (swap12 : ∀ x y z, B x y z = B y x z)
    (swap23 : ∀ x y z, B x y z = B x z y)
    (x y C : V) (hC : C = (1/2 : ℝ) • (x+y))
    (hSame : B y y y = B x x x)
    (hMixed : B y y x = B x x y)
    (hPos : 0 < B C C C)
    (hAF : (B x C C)^2 ≥ B x y C * B C C C) :
    B C C C ≤ B x x x := by
  have hxyx : B x y x = B x x y := swap23 _ _ _
  have hyxx : B y x x = B x x y := (swap12 _ _ _).trans hxyx
  have hxyy : B x y y = B x x y := (swap12 _ _ _).trans ((swap23 _ _ _).trans hMixed)
  have hyxy : B y x y = B x x y := (swap23 _ _ _).trans hMixed
  have aMass : 4 * B C C C = B x x x + 3 * B x x y := by
    rw [hC]
    simp only [map_smul, map_add, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hxyx, hyxx, hxyy, hyxy, hSame, hMixed]
    ring
  have aMixed : B x C C = B C C C := by
    have H := aMass
    rw [hC] at H ⊢
    simp only [map_smul, map_add, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hxyx, hyxx, hxyy, hyxy, hSame, hMixed] at H ⊢
    ring
  have cMixed : B x y C = B x x y := by
    rw [hC]
    simp only [map_smul, map_add, smul_eq_mul, hxyx, hxyy]
    ring
  rw [aMixed, cMixed, sq] at hAF
  have hc : B x x y ≤ B C C C := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) hPos]
  linarith

#print axioms cone_bound_from_mixed_AF
end
end SchneiderThree
