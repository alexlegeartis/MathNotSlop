import H
import Mathlib.Analysis.Convex.Deriv
namespace ZE
open Set Filter
open scoped BigOperators Topology

noncomputable def rightSlope (G:GroupLog) (x:ℝ) : ℝ:=derivWithin (h G) (Ioi x) x

/-- Faithful quantified tail form of liminf x h'_+(x)/h(x)>0. -/
def DerivativeCriterion (G:GroupLog) : Prop :=
  ∃ c:ℝ,0<c ∧ ∃ M:ℝ,0<M ∧ ∀ x:ℝ,M≤x → c*h G x≤x*rightSlope G x

lemma interior_pos {x:ℝ} (hx:0<x) : x∈interior (Ici (0:ℝ)):=by
  rw [interior_Ici]; exact hx

lemma rightSlope_diff (G:GroupLog) {x:ℝ} (hx:0<x) :
    DifferentiableWithinAt ℝ (h G) (Ioi x) x:=by
  have H:=((h_concave G).neg.differentiableWithinAt_Ioi_of_mem_interior (interior_pos hx))
  simpa using H.neg
lemma leftSlope_diff (G:GroupLog) {x:ℝ} (hx:0<x) :
    DifferentiableWithinAt ℝ (h G) (Iio x) x:=by
  have H:=((h_concave G).neg.differentiableWithinAt_Iio_of_mem_interior (interior_pos hx))
  simpa using H.neg
lemma right_le_left (G:GroupLog) {x:ℝ} (hx:0<x) :
    rightSlope G x≤derivWithin (h G) (Iio x) x:=by
  have H:=(h_concave G).neg.leftDeriv_le_rightDeriv_of_mem_interior (interior_pos hx)
  have L := (leftSlope_diff G hx).hasDerivWithinAt.neg.derivWithin (uniqueDiffWithinAt_Iio x)
  have R := (rightSlope_diff G hx).hasDerivWithinAt.neg.derivWithin (uniqueDiffWithinAt_Ioi x)
  change derivWithin (-h G) (Iio x) x≤derivWithin (-h G) (Ioi x) x at H
  rw [L,R] at H
  exact neg_le_neg_iff.mp H

lemma secant_le_right (G:GroupLog) {x y:ℝ} (hx:0<x) (hxy:x<y) :
    (h G y-h G x)/(y-x)≤rightSlope G x:=by
  have H:=(h_concave G).slope_le_rightDeriv (show x∈Ici 0 from hx.le)
    (show y∈Ici 0 from (hx.trans hxy).le) hxy (rightSlope_diff G hx)
  simpa [slope,rightSlope,div_eq_mul_inv,mul_comm] using H

lemma right_le_secant (G:GroupLog) {x y:ℝ} (hx:0<x) (hxy:x<y) :
    rightSlope G y≤(h G y-h G x)/(y-x):=by
  have hy:=hx.trans hxy
  have H:=(h_concave G).leftDeriv_le_slope (show x∈Ici 0 from hx.le)
    (show y∈Ici 0 from hy.le) hxy (leftSlope_diff G hy)
  exact (right_le_left G hy).trans (by simpa [slope,div_eq_mul_inv,mul_comm] using H)

theorem derivative_iff_dilation (G:GroupLog) : DerivativeCriterion G ↔ Dilation G:=by
  constructor
  · rintro ⟨c,hc,M,hM,H⟩
    refine ⟨2,by norm_num,1+c/2,by linarith,M,hM,?_⟩
    intro x hxM
    have hx:=hM.trans_le hxM
    have I:=H (2*x) (by linarith)
    have J:=right_le_secant G hx (show x<2*x by linarith)
    have K:= (le_div_iff₀ (by linarith : 0<2*x-x)).mp J
    have c0:=mul_le_mul_of_nonneg_left (h_mono G hx.le (show x≤2*x by linarith)) hc.le
    nlinarith
  · rintro ⟨A,hA,r,hr,M,hM,H⟩
    refine ⟨(r-1)/(A-1),div_pos (by linarith) (by linarith),M,hM,?_⟩
    intro x hxM
    have hx:=hM.trans_le hxM
    have hy:x<A*x:=by nlinarith
    have I:=H x hxM
    have J:=secant_le_right G hx hy
    have K:=(div_le_iff₀ (sub_pos.mpr hy)).mp J
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by linarith : 0<A-1)).mpr
    nlinarith
end ZE
