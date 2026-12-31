import Circle
import Mathlib.Analysis.Complex.Isometry
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
open scoped BigOperators Real InnerProductSpace ENNReal
open Set Function Module
namespace Bacher
noncomputable section

/-- Genuine (m+2)-dimensional Euclidean space, with the L² product metric,
not the ordinary max-norm product. -/
abbrev Space (m : ℕ) := WithLp 2 (ℂ×EuclideanSpace ℝ (Fin m))
def plane {m : ℕ} (z : ℂ) : Space m := WithLp.toLp 2 (z,0)
def axes {m : ℕ} (i : Fin m) : Space m := WithLp.toLp 2 (0,EuclideanSpace.single i 1)
def planePart {m : ℕ} (x : Space m) : ℂ := (WithLp.ofLp x).1
def cubePart {m : ℕ} (x : Space m) : EuclideanSpace ℝ (Fin m) := (WithLp.ofLp x).2

theorem space_finrank (m : ℕ) : finrank ℝ (Space m)=m+2 := by
  have H := (WithLp.linearEquiv 2 ℝ (ℂ×EuclideanSpace ℝ (Fin m))).finrank_eq
  rw [Module.finrank_prod,Complex.finrank_real_complex,finrank_euclideanSpace,Fintype.card_fin] at H
  change finrank ℝ (WithLp 2 (ℂ×EuclideanSpace ℝ (Fin m)))=m+2
  rw [H]; omega

theorem plane_injective (m : ℕ) : Injective (plane (m:=m)) := by
  intro x y he
  exact congrArg planePart he

theorem planePart_plane {m : ℕ} (z : ℂ) : planePart (plane (m:=m) z)=z := rfl
theorem cubePart_plane {m : ℕ} (z : ℂ) : cubePart (plane (m:=m) z)=0 := rfl
theorem plane_add {m : ℕ} (x y : ℂ) : plane (m:=m) (x+y)=plane x+plane y := by
  apply WithLp.ofLp_injective; simp [plane]
theorem plane_smul {m : ℕ} (a : ℝ) (x : ℂ) : plane (m:=m) (a•x)=a•plane x := by
  apply WithLp.ofLp_injective; simp [plane]
theorem plane_neg {m : ℕ} (x : ℂ) : plane (m:=m) (-x)=-plane x := by
  apply WithLp.ofLp_injective; simp [plane]
theorem plane_inner {m : ℕ} (z : ℂ) (x : Space m) : ⟪plane z,x⟫_ℝ=⟪z,planePart x⟫_ℝ := by simp [plane,planePart]
theorem plane_norm {m : ℕ} (z : ℂ) : ‖plane (m:=m) z‖=‖z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,plane_inner,planePart_plane,real_inner_self_eq_norm_sq]
theorem axes_inner {m : ℕ} (i : Fin m) (x : Space m) : ⟪axes i,x⟫_ℝ=cubePart x i := by
  simp [axes,cubePart,EuclideanSpace.inner_single_left]
theorem axes_norm {m : ℕ} (i : Fin m) : ‖axes i‖=1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq,axes_inner]
  simp [axes,cubePart]

def circleElt (n : ℕ) (j : ℤ) : Circle := ⟨normal n j,by change normal n j∈Metric.sphere (0:ℂ) 1; simpa [Metric.mem_sphere,dist_zero_right] using normal_norm n j⟩
def rotate (m n : ℕ) (j : ℤ) : Space m≃ₗᵢ[ℝ]Space m :=
  LinearIsometryEquiv.withLpProdCongr 2 (rotation (circleElt n j)) (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin m)))

theorem rotate_planePart {m n : ℕ} (j : ℤ) (x : Space m) : planePart (rotate m n j x)=normal n j*planePart x := rfl
theorem rotate_cubePart {m n : ℕ} (j : ℤ) (x : Space m) : cubePart (rotate m n j x)=cubePart x := rfl
theorem rotate_zero (m n : ℕ) (x : Space m) : rotate m n 0 x=x := by
  apply WithLp.ofLp_injective; apply Prod.ext
  · change normal n 0*planePart x=planePart x; rw [normal_zero,one_mul]
  · rfl

theorem rotate_add (m n : ℕ) (i j : ℤ) (x : Space m) : rotate m n i (rotate m n j x)=rotate m n (i+j) x := by
  apply WithLp.ofLp_injective; apply Prod.ext
  · change planePart (rotate m n i (rotate m n j x))=planePart (rotate m n (i+j) x)
    rw [rotate_planePart,rotate_planePart,rotate_planePart,← normal_mul,mul_assoc]
  · rfl

theorem rotate_plane (m n : ℕ) (j : ℤ) (z : ℂ) : rotate m n j (plane z)=plane (normal n j*z) := by
  apply WithLp.ofLp_injective; rfl

theorem rotate_normal (m n : ℕ) (i j : ℤ) : rotate m n i (plane (normal n j))=plane (normal n (i+j)) := by
  rw [rotate_plane,normal_mul]
theorem rotate_middle (m n : ℕ) (i j : ℤ) : rotate m n i (plane (middle n j))=plane (middle n (i+j)) := by
  rw [rotate_plane,normal_mul_middle]
theorem rotate_axes (m n : ℕ) (i : ℤ) (j : Fin m) : rotate m n i (axes j)=axes j := by
  apply WithLp.ofLp_injective; apply Prod.ext
  · change normal n i*0=0; simp
  · rfl

theorem rotate_symm_apply (m n : ℕ) (j : ℤ) (x : Space m) : (rotate m n j).symm x=rotate m n (-j) x := by
  apply (rotate m n j).injective
  rw [LinearIsometryEquiv.apply_symm_apply,rotate_add,add_neg_cancel,rotate_zero]
end
end Bacher
