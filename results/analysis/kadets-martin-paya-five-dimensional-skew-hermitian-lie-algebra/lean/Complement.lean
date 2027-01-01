import Base
import Mathlib.Tactic.Linarith
namespace KMP.CompactBracket
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma complement (B : CompactBracket E) {x y z u v : E} {M : ℝ}
    (hm : 0 < M) (xy : B.br x y = M • z) (yz : B.br y z = M • x)
    (zx : B.br z x = M • y) (hv : ‖v‖ = 1)
    (ux : ⟪u,x⟫_ℝ = 0) (uy : ⟪u,y⟫_ℝ = 0) (uz : ⟪u,z⟫_ℝ = 0)
    (vx : ⟪v,x⟫_ℝ = 0) (vy : ⟪v,y⟫_ℝ = 0) (vz : ⟪v,z⟫_ℝ = 0)
    (vu : ⟪v,u⟫_ℝ = 0)
    (total : ∀ w, ⟪w,x⟫_ℝ = 0 → ⟪w,y⟫_ℝ = 0 → ⟪w,z⟫_ℝ = 0 →
      ⟪w,u⟫_ℝ = 0 → ⟪w,v⟫_ℝ = 0 → w = 0) :
    B.br x u = 0 ∧ B.br x v = 0 ∧ B.br u v = 0 := by
  have xz := (B.antisymm x z).trans (congrArg Neg.neg zx)
  have yx := (B.antisymm y x).trans (congrArg Neg.neg xy)
  have zy := (B.antisymm z y).trans (congrArg Neg.neg yz)
  have axis (w : E) (wx : ⟪w,x⟫_ℝ = 0) (wy : ⟪w,y⟫_ℝ = 0)
      (wz : ⟪w,z⟫_ℝ = 0) (wu : ⟪w,u⟫_ℝ = 0) :
      w = ⟪w,v⟫_ℝ • v := by
    apply sub_eq_zero.mp
    apply total <;> simp [inner_sub_left,real_inner_smul_left,wx,wy,wz,wu,
      vx,vy,vz,vu,real_inner_self_eq_norm_sq,hv]
  have rot (a : E) (ax : ⟪u,B.br a x⟫_ℝ = 0) (ay : ⟪u,B.br a y⟫_ℝ = 0)
      (az : ⟪u,B.br a z⟫_ℝ = 0) :
      B.br a u = ⟪B.br a u,v⟫_ℝ • v :=
    axis _ (by rw [B.skew,ax,neg_zero]) (by rw [B.skew,ay,neg_zero])
      (by rw [B.skew,az,neg_zero]) (B.inner_right _ _)
  have rx := rot x (by simp [B.alt]) (by simp [xy,real_inner_smul_right,uz])
    (by simp [xz,real_inner_smul_right,uy])
  have ry := rot y (by simp [yx,real_inner_smul_right,uz]) (by simp [B.alt])
    (by simp [yz,real_inner_smul_right,ux])
  have rz := rot z (by simp [zx,real_inner_smul_right,uy])
    (by simp [zy,real_inner_smul_right,ux]) (by simp [B.alt])
  have kill (a b c : E) (bc : B.br b c = M • a)
      (rb : B.br b u = ⟪B.br b u,v⟫_ℝ • v)
      (rc : B.br c u = ⟪B.br c u,v⟫_ℝ • v) : ⟪B.br a u,v⟫_ℝ = 0 := by
    have h := congrArg (fun w => ⟪w,v⟫_ℝ) (B.jacobi b c u)
    rw [bc,B.smul_left,inner_add_left,real_inner_smul_left,rc,rb,
      B.smul_right,B.smul_right,real_inner_smul_left,real_inner_smul_left,
      B.inner_right,B.inner_right,mul_zero,mul_zero,add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hm.ne'
  have kx := kill x y z yz ry rz
  have ky := kill y z x zx rz rx
  have kz := kill z x y xy rx ry
  have uv : B.br u v = 0 := by
    apply total
    · exact (B.cyclic x u v).symm.trans kx
    · exact (B.cyclic y u v).symm.trans ky
    · exact (B.cyclic z u v).symm.trans kz
    · exact B.inner_left _ _
    · exact B.inner_right _ _
  refine ⟨rx.trans (by rw [kx,zero_smul]),?_,uv⟩
  apply total
  · exact B.inner_left _ _
  · simp [B.skew x v y,xy,real_inner_smul_right,vz]
  · simp [B.skew x v z,xz,real_inner_smul_right,vy]
  · rw [B.cyclic,B.antisymm v u,uv,neg_zero,inner_zero_left]
  · exact B.inner_right _ _
end KMP.CompactBracket
