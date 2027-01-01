import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
namespace BKV
noncomputable def margin (g : ℝ) := 1/(6*g^2+3*g^4)

lemma margin_pos {g : ℝ} (hg : 0 < g) : 0 < margin g := by
  unfold margin; positivity

theorem curvature {g : ℝ} (hg : 0 < g) (v w : ℝ) :
    (-2/g^2)*v^2+4/g^3*v*w-7/(3*g^4)*w^2 ≤ -(margin g)*(v^2+w^2) := by
  have he : -((-2/g^2)*v^2+4/g^3*v*w-7/(3*g^4)*w^2)*(6*g^2+3*g^4) =
      v^2+w^2 + (v-2*w/g)^2 + (10+6*g^2)*(v-w/g)^2 := by
    field_simp
    <;> ring
  unfold margin
  rw [neg_mul (1/(6*g^2+3*g^4)) (v^2+w^2), one_div, inv_mul_eq_div]
  suffices hh : (v^2+w^2)/(6*g^2+3*g^4) ≤ -((-2/g^2)*v^2+4/g^3*v*w-7/(3*g^4)*w^2) by linarith only [hh]
  apply (div_le_iff₀ (by positivity : 0 < 6*g^2+3*g^4)).mpr
  rw [he]
  exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) (le_add_of_nonneg_right (by positivity))

theorem robust_curvature {g A B C : ℝ} (hg : 0 < g)
    (ha : |A-(-2/g^2)| ≤ margin g/4)
    (hb : |B-2/g^3| ≤ margin g/4)
    (hc : |C-(-7/(3*g^4))| ≤ margin g/4) (v w : ℝ) :
    A*v^2+2*B*v*w+C*w^2 ≤ -(margin g/2)*(v^2+w^2) := by
  have hv := mul_le_mul_of_nonneg_right (abs_le.mp ha).2 (sq_nonneg v)
  have hw := mul_le_mul_of_nonneg_right (abs_le.mp hc).2 (sq_nonneg w)
  have hs := mul_le_mul_of_nonneg_right (abs_le.mp hb).2 (sq_nonneg (v+w))
  have hd := mul_le_mul_of_nonneg_right (abs_le.mp hb).1 (sq_nonneg (v-w))
  linear_combination curvature hg v w + hv + hw + hs / 2 + hd / 2

open Set
theorem segment_strict {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    {e v w : ℝ} (he : 0 < e) (hne : 0 < v^2+w^2)
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, deriv (deriv f) t ≤ -(e/2)*(v^2+w^2)) :
    StrictConcaveOn ℝ (Icc 0 1) f := by
  apply strictConcaveOn_of_deriv2_neg (convex_Icc _ _) hf
  rw [interior_Icc]
  intro t ht
  exact (hd t ht).trans_lt (mul_neg_of_neg_of_pos (neg_neg_of_pos (half_pos he)) hne)
end BKV
