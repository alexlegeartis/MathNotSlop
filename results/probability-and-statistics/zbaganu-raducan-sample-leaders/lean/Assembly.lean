import Leaders
import Moments
open MeasureTheory LeadersScalar
namespace ZR
noncomputable section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
private lemma unit_int {f : X → ℝ} (hf : Measurable f) (h : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    Integrable f μ := by
  refine (integrable_const (μ:=μ) (1:ℝ)).mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (h x).1]; exact (h x).2
private lemma err_int {f : X → ℝ} (hf : Measurable f) (h : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (j : ℕ) :
    Integrable (fun x => (1-f x)*f x^j) μ := by
  refine unit_int (by fun_prop) fun x => ?_
  obtain ⟨h0,h1⟩ := h x
  exact ⟨mul_nonneg (sub_nonneg.mpr h1) (pow_nonneg h0 _),
    (mul_le_of_le_one_left (pow_nonneg h0 _) (by linarith)).trans (pow_le_one₀ h0 h1)⟩
private lemma err_bound {f : X → ℝ} (hf : Measurable f) (h : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (H : ∀ l : ℕ, (l+1:ℝ)*(∫ x, f x^l ∂μ) ≤ 1) (j : ℕ) :
    (∫ x, (1-f x)*f x^j ∂μ) ≤ 4/(j+1:ℝ)^2 := by
  let m := j/2
  let l := j-m
  have he : m+l=j := by unfold l m; omega
  have hm : (j:ℝ)+1 ≤ 2*((m:ℝ)+1) := by exact_mod_cast (show j+1 ≤ 2*(m+1) by unfold m; omega)
  have hl : (j:ℝ)+1 ≤ 2*((l:ℝ)+1) := by exact_mod_cast (show j+1 ≤ 2*(l+1) by unfold l m; omega)
  have hp := moment (μ:=μ) (p:=f) (fun x => (h x).1) (fun x => (h x).2) m l
    (err_int hf h _) (unit_int (by fun_prop) (fun x => ⟨pow_nonneg (h x).1 _,pow_le_one₀ (h x).1 (h x).2⟩)) (H l)
  rw [he] at hp
  have hn : 0 ≤ ∫ x, (1-f x)*f x^j ∂μ :=
    integral_nonneg fun x => mul_nonneg (sub_nonneg.mpr (h x).2) (pow_nonneg (h x).1 _)
  rw [le_div_iff₀ (by positivity),sq]
  linarith [mul_le_mul_of_nonneg_left (mul_le_mul hl hm (by positivity) (by positivity)) hn]
theorem assembled (O : MOrder X) (μ : Measure X) [IsProbabilityMeasure μ] [NullSingletonClass μ] (j : ℕ) :
    (1-1/(j+3:ℝ))*a O μ (j+3)*b O μ (j+3) - 16*(j+3:ℝ)*(j+2)/(j+1:ℝ)^3 ≤ c O μ (j+3) := by
  have ep := err_bound (μ:=μ) (p_meas O μ) (p_bounds O μ)
    (fun l => (a_moment O μ l) ▸ (a_bounds O μ (l+1)).2) j
  have eq := err_bound (μ:=μ) (q_meas O μ) (q_bounds O μ)
    (fun l => (b_moment O μ l) ▸ (b_bounds O μ (l+1)).2) j
  let P := fun y => p O μ y^(j+2)
  let Q := fun x => q O μ x^(j+2)
  let U := fun y => (1-p O μ y)*p O μ y^j
  let V := fun x => (1-q O μ x)*q O μ x^j
  have ip : Integrable P μ := unit_int ((p_meas O μ).pow_const _) fun x =>
    ⟨pow_nonneg (p_bounds O μ x).1 _,pow_le_one₀ (p_bounds O μ x).1 (p_bounds O μ x).2⟩
  have iq : Integrable Q μ := unit_int ((q_meas O μ).pow_const _) fun x =>
    ⟨pow_nonneg (q_bounds O μ x).1 _,pow_le_one₀ (q_bounds O μ x).1 (q_bounds O μ x).2⟩
  have iu : Integrable U μ := err_int (p_meas O μ) (p_bounds O μ) _
  have iv : Integrable V μ := err_int (q_meas O μ) (q_bounds O μ) _
  have ih : Integrable (fun z => h O μ z^(j+1)) (μ.prod μ) :=
    unit_int ((h_meas O μ).pow_const _) fun z =>
      ⟨pow_nonneg (h_bounds O μ z).1 _,pow_le_one₀ (h_bounds O μ z).1 (h_bounds O μ z).2⟩
  have hh := integral_mono ((iq.mul_prod ip).sub ((iv.mul_prod iu).const_mul (j+1:ℝ))) ih
    (by
      intro z
      obtain ⟨p0,p1⟩ := p_bounds O μ z.2
      obtain ⟨q0,q1⟩ := q_bounds O μ z.1
      change Q z.1*P z.2 - (j+1:ℝ)*(V z.1*U z.2) ≤ _
      unfold Q P U V
      have t := sandwich p0 p1 q0 q1 (h_bounds O μ z).1 (h_lower O μ z) j
      have u := mul_le_mul (pow_le_pow_of_le_one p0 p1 (Nat.le_succ (j+1)))
        (pow_le_pow_of_le_one q0 q1 (Nat.le_succ (j+1))) (pow_nonneg q0 _) (pow_nonneg p0 _)
      rw [mul_comm (q O μ z.1 ^ (j+2)),mul_comm ((1-q O μ z.1)*q O μ z.1^j),← mul_assoc]
      exact (sub_le_sub u le_rfl).trans t)
  simp only [Pi.sub_apply] at hh
  rw [integral_sub (iq.mul_prod ip) ((iv.mul_prod iu).const_mul (j+1:ℝ)),integral_const_mul,
    integral_prod_mul,integral_prod_mul] at hh
  have nu : 0 ≤ ∫ y, U y ∂μ := integral_nonneg fun y =>
    mul_nonneg (sub_nonneg.mpr (p_bounds O μ y).2) (pow_nonneg (p_bounds O μ y).1 _)
  have e := mul_le_mul eq ep nu (by positivity)
  change (∫ x,V x ∂μ)*(∫ y,U y ∂μ) ≤ _ at e
  erw [a_moment O μ (j+2),b_moment O μ (j+2),c_moment O μ (j+1) (by omega)]
  push_cast
  unfold P Q at hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity))
  have e' := mul_le_mul_of_nonneg_left e (show 0 ≤ ((j:ℝ)+3)*(j+2)*(j+1) by positivity)
  convert sub_le_sub_left e' (((j:ℝ)+3)*(j+2)*((∫ x,q O μ x^(j+2) ∂μ)*(∫ y,p O μ y^(j+2) ∂μ))) using 1 <;>
    field_simp <;> ring
end
end ZR
