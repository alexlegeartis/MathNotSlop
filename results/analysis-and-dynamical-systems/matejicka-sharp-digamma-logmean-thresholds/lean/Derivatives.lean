import Model
import Mathlib.Analysis.Calculus.Deriv.MeanValue
open Set Filter
namespace Matejicka
noncomputable section

lemma psi_deriv (P : Known) {x : ℝ} (hx : 0 < x) :
    HasDerivAt psi (trigamma x) x := by
  exact ((P.smooth.differentiableOn (by norm_num)).differentiableAt
    (Ioi_mem_nhds hx)).hasDerivAt

lemma trigamma_smooth (P : Known) : ContDiffOn ℝ 1 trigamma (Ioi 0) :=
  P.smooth.deriv_of_isOpen isOpen_Ioi (by norm_num)

lemma trigamma_deriv (P : Known) {x : ℝ} (hx : 0 < x) :
    HasDerivAt trigamma (psi2 x) x := by
  exact ((trigamma_smooth P).differentiableOn_one.differentiableAt
    (Ioi_mem_nhds hx)).hasDerivAt

lemma F_deriv (P : Known) (s : ℝ) : HasDerivAt F (H s) s := by
  unfold F H
  convert (psi_deriv P (Real.exp_pos s)).comp s (Real.hasDerivAt_exp s) using 1 <;>
    first | rfl | ring

lemma H_deriv (P : Known) (s : ℝ) :
    HasDerivAt H (H s+(Real.exp s)^2*psi2 (Real.exp s)) s := by
  unfold H
  convert (Real.hasDerivAt_exp s).mul
    ((trigamma_deriv P (Real.exp_pos s)).comp s (Real.hasDerivAt_exp s)) using 1 <;>
      first | rfl | (simp only [Function.comp_apply]; ring)

lemma G_deriv (P : Known) {y : ℝ} (hy : 0 < y) :
    HasDerivAt G (-psi2 (1/y)/y^3-trigamma (1/y)/y^2) y := by
  have H : HasDerivAt (fun t : ℝ => 1/t) (-1/y^2) y := by
    simpa [one_div,div_eq_mul_inv] using (hasDerivAt_inv hy.ne')
  have HH := (trigamma_deriv P (one_div_pos.mpr hy)).comp y H
  unfold G
  convert HH.div (hasDerivAt_id' y) hy.ne' using 1 <;>
    first | rfl | (simp only [Function.comp_apply]; field_simp [hy.ne'] <;> ring)

lemma H_G (s : ℝ) : H s=G (Real.exp (-s)) := by
  simp [H,G,Real.exp_neg,one_div,div_eq_mul_inv,mul_comm]

lemma J_nonpos {c : ℝ} (hc : J c=0)
    (h : ∀ x : ℝ, 0 < x → x < c → J x < 0) {x : ℝ} (hx : 0 < x) (hle : x ≤ c) :
    J x ≤ 0 := by
  rcases lt_or_eq_of_le hle with hlt|he
  · exact (h x hx hlt).le
  · simpa [he,hc]

lemma J_nonneg {c : ℝ} (hc : J c=0)
    (h : ∀ x : ℝ, c < x → 0 < J x) {x : ℝ} (hx : c ≤ x) :
    0 ≤ J x := by
  rcases lt_or_eq_of_le hx with hlt|he
  · exact (h x hlt).le
  · simpa [←he,hc]

lemma H_slope_identity (P : Known) (s : ℝ) :
    deriv H s+(2/3:ℝ)*H s = Real.exp s*J (Real.exp s)/3 := by
  rw [(H_deriv P s).deriv]
  unfold H J
  ring

lemma G_slope_identity (P : Known) {y : ℝ} (hy : 0 < y) :
    y*deriv G y-(2/3:ℝ)*G y = -J (1/y)/(3*y) := by
  rw [(G_deriv P hy).deriv]
  unfold G J
  field_simp [hy.ne']
  ring

/-- Ratio of H on two points of an interval on the negative-sign side. -/
theorem H_small (P : Known) {c s h : ℝ} (hc : J c=0)
    (hneg : ∀ x:ℝ, 0 < x → x < c → J x < 0)
    (hh : 0 ≤ h) (hb : Real.exp (s+h) ≤ c) :
    H (s+h) ≤ Real.exp (-(2*h/3))*H s := by
  let g (t : ℝ) := Real.exp (2*t/3)*H t
  have hg (t : ℝ) : HasDerivAt g
      (Real.exp (2*t/3)*(deriv H t+(2/3:ℝ)*H t)) t := by
    have H' := (((hasDerivAt_id' t).const_mul 2).div_const 3).exp
    convert H'.mul (H_deriv P t) using 1 <;>
      first | rfl | (rw [(H_deriv P t).deriv]; ring)
  have hm : AntitoneOn g (Icc s (s+h)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun t _ => (hg t).continuousAt.continuousWithinAt
    · exact fun t _ => (hg t).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ≤ s+h := (interior_subset ht).2
      have J0 := J_nonpos hc hneg (Real.exp_pos t) ((Real.exp_le_exp.mpr ht').trans hb)
      rw [(hg t).deriv,H_slope_identity P t]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos t).le J0) (by norm_num))
  have hs : s ≤ s+h := by linarith
  have E := hm (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs) hs
  unfold g at E
  have ex : Real.exp (2*(s+h)/3)=Real.exp (2*s/3)*Real.exp (2*h/3) := by
    rw [←Real.exp_add]
    congr 1
    ring
  rw [ex,mul_assoc] at E
  have E' := le_of_mul_le_mul_left E (Real.exp_pos (2*s/3))
  rw [Real.exp_neg,←div_eq_inv_mul]
  exact (le_div_iff₀ (Real.exp_pos _)).mpr (by simpa [mul_comm] using E')

end
end Matejicka
