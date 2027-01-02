import BasicTrig
open Real Set
namespace TkScalar
noncomputable section
def diffE (l x : ℝ) := π * sin (l*x) * cos (π*x) - l * cos (l*x) * sin (π*x)
lemma ddiffE (l x : ℝ) :
    HasDerivAt (diffE l) ((l^2-π^2)*sin (l*x)*sin (π*x)) x := by
  have a : HasDerivAt (fun y => l*y) l x := by simpa using (hasDerivAt_id' x).const_mul l
  have b : HasDerivAt (fun y => π*y) π x := by simpa using (hasDerivAt_id' x).const_mul π
  have h := ((a.sin.const_mul π).mul b.cos).sub ((a.cos.const_mul l).mul b.sin)
  convert h using 1 <;> first | rfl | ring
lemma halfpos {l x : ℝ} (hl : π < l) (hx : 0 < x) (hc : l*x < π/2) :
    0 < sin (l*x) ∧ 0 < sin (π*x) := by
  have h := mul_lt_mul_of_pos_right hl hx
  have lp := pi_pos.trans hl
  exact ⟨sin_pos_of_pos_of_lt_pi (mul_pos lp hx) (by linarith [pi_pos]),
    sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hx) (by linarith [pi_pos])⟩
lemma diffEpos {l x : ℝ} (hl : π < l) (hx : 0 < x) (hc : l*x < π/2) :
    0 < diffE l x := by
  have lp := pi_pos.trans hl
  have h : StrictMonoOn (diffE l) (Icc 0 x) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 x)
    · exact fun t _ => (ddiffE l t).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(ddiffE l t).deriv]
      have p := halfpos hl ht.1 ((mul_lt_mul_of_pos_left ht.2 lp).trans hc)
      exact mul_pos (mul_pos (by nlinarith [pi_pos]) p.1) p.2
  have p := h (left_mem_Icc.mpr hx.le) (right_mem_Icc.mpr hx.le) hx
  simpa only [show diffE l 0 = 0 by simp [diffE]] using p
lemma sinratio {l x y : ℝ} (hl : π < l) (hx : 0 < x) (hxy : x < y) (hy : l*y < π/2) :
    sin (l*y)/sin (π*y) < sin (l*x)/sin (π*x) := by
  have lp := pi_pos.trans hl
  have der (t : ℝ) (ht : t ∈ Icc x y) :
      HasDerivAt (fun z => sin (l*z)/sin (π*z)) (-diffE l t / sin (π*t)^2) t := by
    have p := halfpos hl (hx.trans_le ht.1) ((mul_le_mul_of_nonneg_left ht.2 lp.le).trans_lt hy)
    have a : HasDerivAt (fun z => l*z) l t := by simpa using (hasDerivAt_id' t).const_mul l
    have b : HasDerivAt (fun z => π*z) π t := by simpa using (hasDerivAt_id' t).const_mul π
    convert a.sin.div b.sin p.2.ne' using 1 <;> first | rfl | (unfold diffE; ring)
  have m : StrictAntiOn (fun z => sin (l*z)/sin (π*z)) (Icc x y) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc x y)
    · exact fun t ht => (der t ht).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(der t (Ioo_subset_Icc_self ht)).deriv]
      have q := (mul_lt_mul_of_pos_left ht.2 lp).trans hy
      exact div_neg_of_neg_of_pos (neg_neg_of_pos (diffEpos hl (hx.trans ht.1) q))
        (sq_pos_of_pos (halfpos hl (hx.trans ht.1) q).2)
  exact m (left_mem_Icc.mpr hxy.le) (right_mem_Icc.mpr hxy.le) hxy
end
end TkScalar
