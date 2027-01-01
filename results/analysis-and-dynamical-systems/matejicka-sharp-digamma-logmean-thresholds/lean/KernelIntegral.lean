import Model
import KConvex
open Set MeasureTheory
namespace Matejicka
noncomputable section

lemma k_bound {z : ℝ} (hz : 0 < z) : 1 ≤ k z ∧ k z ≤ 1+z := by
  have hd : 0 < 1-Real.exp (-z) := by
    have H := Real.exp_lt_exp.mpr (show -z < 0 by linarith)
    rw [Real.exp_zero] at H
    linarith
  constructor
  · rw [k,le_div_iff₀ hd,one_mul]
    linarith [Real.add_one_le_exp (-z)]
  · rw [k,div_le_iff₀ hd]
    have H := mul_le_mul_of_nonneg_right (Real.add_one_le_exp z) (Real.exp_pos (-z)).le
    rw [←Real.exp_add,add_neg_cancel,Real.exp_zero] at H
    linarith

lemma G_integral (P : Known) {y : ℝ} (hy : 0 < y) :
    G y = ∫ t in Ioi (0:ℝ), Real.exp (-t)*k (t*y) := by
  rw [G,P.trigamma_integral (1/y) (by positivity)]
  let f (t : ℝ) := Real.exp (-(1/y)*t)*t/(1-Real.exp (-t))
  have E := integral_comp_mul_right_Ioi f 0 hy
  rw [zero_mul,smul_eq_mul] at E
  have H : (∫ t in Ioi (0:ℝ), Real.exp (-t)*k (t*y)) =
      ∫ t in Ioi (0:ℝ), f (t*y) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    unfold f k
    dsimp
    rw [show -(1/y)*(t*y)= -t by field_simp [hy.ne'] <;> ring]
    ring
  rw [H,E]
  simp [f,div_eq_mul_inv,mul_comm]

lemma exp_t_integrable : IntegrableOn (fun t : ℝ => Real.exp (-t)*t) (Ioi 0) := by
  have H := Real.GammaIntegral_convergent (s:=2) (by norm_num)
  norm_num at H
  simpa only [Real.rpow_one] using H

lemma kernel_integrable {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun t : ℝ => Real.exp (-t)*k (t*y)) (Ioi 0) := by
  have H : IntegrableOn (fun t : ℝ => Real.exp (-t)*(1+t*y)) (Ioi 0) := by
    have H' := (integrableOn_exp_neg_Ioi 0).add (exp_t_integrable.mul_const y)
    have E : (fun t : ℝ => Real.exp (-t)*(1+t*y)) =
      (fun t : ℝ => Real.exp (-t)+(Real.exp (-t)*t)*y) := by
      funext t
      ring
    rw [E]
    exact H' 
  apply H.mono'
  · apply Measurable.aestronglyMeasurable
    unfold k
    fun_prop
  · apply (ae_restrict_iff' measurableSet_Ioi).mpr
    filter_upwards with t ht
    have hz : 0 < t*y := mul_pos ht hy
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (k_pos hz).le)]
    exact mul_le_mul_of_nonneg_left (k_bound hz).2 (Real.exp_pos _).le

lemma G_ge_one (P : Known) {y : ℝ} (hy : 0 < y) : 1 ≤ G y := by
  rw [G_integral P hy,←integral_exp_neg_Ioi_zero]
  apply setIntegral_mono_on (integrableOn_exp_neg_Ioi 0) (kernel_integrable hy) measurableSet_Ioi
  intro t ht
  have H := mul_le_mul_of_nonneg_left (k_bound (mul_pos ht hy)).1 (Real.exp_pos (-t)).le
  simpa using H

lemma G_pos (P : Known) {y : ℝ} (hy : 0 < y) : 0 < G y :=
  zero_lt_one.trans_le (G_ge_one P hy)

lemma trigamma_pos (P : Known) {x : ℝ} (hx : 0 < x) : 0 < trigamma x := by
  have H := G_pos P (one_div_pos.mpr hx)
  rw [G,one_div_one_div] at H
  exact (div_pos_iff.mp H).elim And.left (fun h => False.elim ((not_lt.mpr (one_div_pos.mpr hx).le) h.2))

theorem G_convex (P : Known) : ConvexOn ℝ (Ioi 0) G := by
  refine ⟨convex_Ioi _,?_⟩
  intro x hx y hy a b ha hb hab
  have hxy : 0 < a*x+b*y := by
    have H : 0 < a ∨ 0 < b := by rcases lt_or_eq_of_le ha with h|h <;> first | exact Or.inl h | right; linarith
    rcases H with h|h
    · exact add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg hb hy.le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha hx.le) (mul_pos h hy)
  change G (a*x+b*y) ≤ a*G x+b*G y
  rw [G_integral P hx,G_integral P hy,G_integral P hxy]
  have hi := kernel_integrable hx
  have hj := kernel_integrable hy
  rw [←integral_const_mul,←integral_const_mul,←integral_add (hi.const_mul a) (hj.const_mul b)]
  apply setIntegral_mono_on (kernel_integrable hxy) ((hi.const_mul a).add (hj.const_mul b)) measurableSet_Ioi
  intro t ht
  have E := k_convex.2 (x:=t*x) (y:=t*y) (mem_Ioi.mpr (mul_pos (mem_Ioi.mp ht) (mem_Ioi.mp hx))) (mem_Ioi.mpr (mul_pos (mem_Ioi.mp ht) (mem_Ioi.mp hy))) ha hb hab
  change k (a*(t*x)+b*(t*y)) ≤ a*k (t*x)+b*k (t*y) at E
  rw [show t*(a*x+b*y)=a*(t*x)+b*(t*y) by ring]
  calc
    _ ≤ Real.exp (-t)*(a*k (t*x)+b*k (t*y)) :=
      mul_le_mul_of_nonneg_left E (Real.exp_pos _).le
    _ = _ := by simp only [Pi.add_apply,mul_comm t x,mul_comm t y]; ring

end
end Matejicka
