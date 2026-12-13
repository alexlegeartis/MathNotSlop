import PlaneXY
import VolumeQuad
import Budget

namespace OSP.Kuperberg
open MeasureTheory Set KuperbergQuadrilateral

def restoreBox (l b x y : ℝ) : XY →ᵃ[ℝ] XY :=
  (mkLin2 (x,0) (0,y)).toAffineMap + AffineMap.const ℝ XY (-l,-b)

@[simp] theorem restoreBox_apply (l b x y : ℝ) (p : XY) :
    restoreBox l b x y p = (x*p.1-l,y*p.2-b) := by
  ext <;> simp [restoreBox,mkLin2_apply] <;> ring

theorem restoreBox_volume (l b x y : ℝ) (hx : 0≤x) (hy : 0≤y) (K : Set XY) :
    volume (restoreBox l b x y '' K)=ENNReal.ofReal (x*y)*volume K := by
  have ee : restoreBox l b x y '' K =
    (fun p : XY => ((-l,-b):XY)+mkLin2 (x,0) (0,y) p) '' K := by
    congr 1
    funext p
    ext <;> simp [mkLin2_apply] <;> ring
  rw [ee,volume_image_affine]
  simp [det2,abs_of_nonneg (mul_nonneg hx hy)]

theorem upper_from_unit_quad {K : Set XY} {l b x y : ℝ}
    (hx : 0<x) (hy : 0<y)
    (hmin : ∀ a b c d : XY,
      K⊆convexHull ℝ ({a,b,c,d} : Set XY) → 8≤quadArea a b c d)
    {a b₁ c d : XY}
    (hsub : ∀ p ∈ K, ((p.1+l)/x,(p.2+b)/y) ∈ convexHull ℝ ({a,b₁,c,d}:Set XY))
    (hsmall : quadArea a b₁ c d < 8/(x*y)) :
    False := by
  let F := restoreBox l b x y
  let Q : Set XY := convexHull ℝ ({a,b₁,c,d} : Set XY)
  have he : F '' Q = convexHull ℝ ({F a,F b₁,F c,F d} : Set XY) := by
    dsimp [Q]
    rw [AffineMap.image_convexHull]
    congr 1
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      simp only [mem_insert_iff,mem_singleton_iff] at hw ⊢
      rcases hw with rfl|rfl|rfl|rfl <;> simp
    · intro hz
      simp only [mem_insert_iff,mem_singleton_iff] at hz
      rcases hz with rfl|rfl|rfl|rfl
      · exact ⟨a,by simp,rfl⟩
      · exact ⟨b₁,by simp,rfl⟩
      · exact ⟨c,by simp,rfl⟩
      · exact ⟨d,by simp,rfl⟩
  have hh : K ⊆ F '' Q := by
    intro p hp
    refine ⟨((p.1+l)/x,(p.2+b)/y),hsub p hp,?_⟩
    dsimp [F]
    rw [restoreBox_apply]
    ext
    · change x*((p.1+l)/x)-l=p.1
      field_simp [hx.ne']
      <;> ring
    · change y*((p.2+b)/y)-b=p.2
      field_simp [hy.ne']
      <;> ring
  rw [he] at hh
  have h8 := hmin _ _ _ _ hh
  have harea := restoreBox_volume l b x y hx.le hy.le Q
  change volume (F '' Q) = _ at harea
  rw [he,volume_quad_formula] at harea
  unfold Q at harea
  rw [volume_quad_formula,←ENNReal.ofReal_mul (mul_nonneg hx.le hy.le)] at harea
  have hlt : x*y*quadArea a b₁ c d < 8 := by
    have := (lt_div_iff₀ (mul_pos hx hy)).mp hsmall
    simpa [mul_comm] using this
  have ineq := (ENNReal.ofReal_lt_ofReal_iff (show (0:ℝ)<8 by norm_num)).mpr hlt
  rw [←harea] at ineq
  exact (not_lt_of_ge (ENNReal.ofReal_le_ofReal h8)) ineq

theorem area_saving_contradiction {x y A g area : ℝ} (hx : 0<x) (hy : 0<y)
    (hbudget : (x*y-8)/(x*y)+A+A^2/4 < 7/500)
    (hgain : 7/500 < g)
    (harea : area ≤ 1-g+A+A^2/4) :
    area < 8/(x*y) := by
  have he : (x*y-8)/(x*y) = 1-8/(x*y) := by
    field_simp [ne_of_gt (mul_pos hx hy)] <;> ring
  rw [he] at hbudget
  linarith
#print axioms upper_from_unit_quad
#print axioms area_saving_contradiction
end OSP.Kuperberg
