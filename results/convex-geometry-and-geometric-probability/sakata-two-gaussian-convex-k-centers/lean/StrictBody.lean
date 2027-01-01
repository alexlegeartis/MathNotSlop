import SmoothRegular
import Mathlib.Analysis.Convex.Strict
namespace Sakata
open Set
variable {m : ℝ}
lemma smooth_strict_convex (n : ℕ) (w e : ℝ) (hm : 0<m) : StrictConvex ℝ (smoothBody n w e m) := by
  intro x hx y hy hxy a b ha hb hab
  change smoothFn w e m x ≤ 1 at hx
  change smoothFn w e m y ≤ 1 at hy
  let g := fun s : ℝ => smoothFn w e m (x+s•(y-x))
  obtain ⟨d,hd,hdd,_⟩ := lineData w e m x (y-x)
  have dg : deriv g = d := funext fun t => (hd t).deriv
  have cv : StrictConvexOn ℝ univ g := by
    apply strictConvexOn_of_deriv2_pos' convex_univ
    · exact fun t _ => (hd t).continuousAt.continuousWithinAt
    intro t _
    obtain ⟨q,hq,hl⟩ := hdd t
    change 0 < deriv (deriv g) t
    rw [dg,hq.deriv]
    exact lt_of_lt_of_le (mul_pos (by norm_num) (div_pos (sq_pos (sub_ne_zero.mpr hxy.symm)) hm)) hl
  have h := cv.2 (mem_univ (0:ℝ)) (mem_univ (1:ℝ)) zero_ne_one ha hb hab
  have eq : x+b•(y-x) = a•x+b•y := by
    rw [smul_sub,show a = 1-b by linarith,sub_smul,one_smul]
    abel
  simp only [g,smul_eq_mul,mul_zero,mul_one,zero_add,zero_smul,one_smul,add_zero,
    show x+(y-x)=y by abel,eq] at h
  let U : Set (X n) := {z | smoothFn w e m z < 1}
  have uo : IsOpen U := isOpen_lt (smoothFn_cont w e m) continuous_const
  have us : U ⊆ smoothBody n w e m := fun z hz => (show smoothFn w e m z < 1 from hz).le
  apply interior_maximal us uo
  exact h.trans_le (by nlinarith [mul_le_mul_of_nonneg_left hx ha.le,mul_le_mul_of_nonneg_left hy hb.le])
end Sakata
