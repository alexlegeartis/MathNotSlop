import ABT.Stationary

/-! Comparison of the two Markov kernels by independent uniforms inside each slab. -/
noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace ABT

lemma mean_diff {α : Type*} [MeasureSpace α] [IsProbabilityMeasure (volume : Measure α)]
    {f g : α → ℝ} (hf : Integrable f) (hg : Integrable g) {c : ℝ}
    (h : ∀ x, |f x - g x| ≤ c) : |(∫ x, f x) - ∫ x, g x| ≤ c := by
  rw [← integral_sub hf hg]
  simpa using norm_integral_le_of_norm_le_const (μ := (volume : Measure α))
    (f := fun x ↦ f x - g x) (C := c) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]; exact h x)

def work (t : ℕ) (x y : ℝ) := |x-y| + bias t y
def actual (t m : ℕ) (x : ℝ) (s : U) := work t x (err m x s)

lemma int_work {α : Type*} [MeasureSpace α] [IsFiniteMeasure (volume : Measure α)]
    (t : ℕ) (x : ℝ) {f : α → ℝ} (h : Integrable f) :
    Integrable (fun a ↦ work t x (f a)) :=
  ((integrable_const x).sub h).abs.add ((bias_lip t).integrable h)

lemma int_actual (t m : ℕ) (x : ℝ) : Integrable (actual t m x) := int_work t x (int_err m x)

lemma int_mix (m k : ℕ) : Integrable fun r ↦ (mix m k r : ℝ) := by
  refine bounded (by unfold mix; fun_prop) 1 fun r ↦ ?_
  rw [abs_of_nonneg (lo _)]; exact top _

lemma mix_diff {m k : ℕ} (hk : k < m) (a b : U) :
    |(mix m k a:ℝ) - (mix m k b:ℝ)| ≤ 1 / m := by
  have hp : (0:ℝ) < m := by exact_mod_cast Nat.zero_lt_of_lt hk
  rw [mix_val hk,mix_val hk,← sub_div,abs_div,abs_of_pos hp]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith [lo a,top b],
    by linarith [lo b,top a]⟩) hp.le

lemma work_diff (t : ℕ) (x y z : ℝ) : |work t x y - work t x z| ≤ 2*|y-z| := by
  unfold work
  rw [add_sub_add_comm]
  have h := abs_abs_sub_abs_le (x-y) (x-z)
  rw [show x-y-(x-z) = z-y by ring, abs_sub_comm z y] at h
  exact (abs_add_le _ _).trans ((add_le_add h (bias_lip t y z)).trans_eq (by ring))

lemma slab (t : ℕ) {m k : ℕ} (hk : k < m) {x : ℝ} (hx : 0 ≤ x) :
    |(∫ a, actual t m x (mix m k a)) -
      (∫ b : U, ∫ a : U, ideal (bias t) x (mix m k b,a))| ≤ 2*x/m := by
  have hor (a : U) : actual t m x (mix m k a) =
      work t x (x*(mix m k a:ℝ) + (a:ℝ)) := by rw [actual,err,(unmix hk a).2]
  have hr : Integrable (fun a ↦ actual t m x (mix m k a)) := by
    simp_rw [hor]; exact int_work t x (((int_mix m k).const_mul x).add integrableU)
  have hi : Integrable (fun p : Box ↦ ideal (bias t) x (mix m k p.1,p.2)) :=
    int_work t x ((((int_mix m k).comp_fst volume).const_mul x).add int_v)
  have bound (b : U) : |(∫ a, actual t m x (mix m k a)) -
      ∫ a : U, ideal (bias t) x (mix m k b,a)| ≤ 2*x/m := by
    have h : Integrable (fun a : U ↦ ideal (bias t) x (mix m k b,a)) :=
      int_work t x ((integrable_const (x*(mix m k b:ℝ))).add integrableU)
    apply mean_diff hr h
    intro a
    rw [hor]
    apply (work_diff t x _ (x*(mix m k b:ℝ) + (a:ℝ))).trans
    rw [add_sub_add_right_eq_sub,← mul_sub,abs_mul,abs_of_nonneg hx]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mix_diff hk a b) hx)
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  simpa only [integral_const,probReal_univ,one_smul] using
    mean_diff (integrable_const (∫ a, actual t m x (mix m k a))) hi.integral_prod_left bound

theorem rounding (t : ℕ) {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : 0 ≤ x) :
    |(∫ s, actual t m x s) - bias (t+1) x| ≤ 2*x/m := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have hi := int_ideal (bias_lip t) x
  rw [show bias (t+1) x = ∫ p, ideal (bias t) x p from rfl, box_int hi, splitU hm (int_actual _ _ _),splitU hm hi.integral_prod_left,
    ← sub_div, abs_div, abs_of_pos hp,← Finset.sum_sub_distrib]
  rw [div_le_iff₀ hp]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _k ∈ range m, (2*x/(m:ℝ)) := sum_le_sum fun k hk ↦ slab t (mem_range.mp hk) hx
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,mul_comm]

theorem one_step (t : ℕ) {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : 0 ≤ x) :
    |(∫ s, actual t m x s) - (bias t x + qbar)| ≤ 2*x/m + rate t * (x+1) := by
  apply (abs_sub_le _ (bias (t+1) x) _).trans
  apply add_le_add (rounding t hm hx)
  rw [← sub_sub]
  exact inc_approx t hx

end ABT
