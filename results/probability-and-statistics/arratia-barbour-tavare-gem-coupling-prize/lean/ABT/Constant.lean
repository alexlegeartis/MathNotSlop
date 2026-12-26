import ABT.Coupling

/-! The ABT series (5.12) and its stationary affine perpetuity. -/
noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace ABT

def u (p : Box) : ℝ := p.1
def v (p : Box) : ℝ := p.2
def affine (x : ℝ) (p : Box) := x * u p + v p

@[fun_prop] lemma meas_u : Measurable u := measurable_subtype_coe.comp measurable_fst
@[fun_prop] lemma meas_v : Measurable v := measurable_subtype_coe.comp measurable_snd
@[fun_prop] lemma meas_affine {α : Type*} [MeasurableSpace α] {x : α → ℝ} {p : α → Box}
    (hx : Measurable x) (hp : Measurable p) : Measurable fun a ↦ affine (x a) (p a) := by
  unfold affine; fun_prop
lemma int_u : Integrable u := integrableU.comp_fst volume
lemma int_v : Integrable v := integrableU.comp_snd volume
lemma mean_u : (∫ p, u p) = 1/2 := by rw [box_int int_u]; simp [u,meanU]
lemma mean_v : (∫ p, v p) = 1/2 := by rw [box_int int_v]; simp [v,meanU]
lemma int_affine (x : ℝ) : Integrable (affine x) := (int_u.const_mul x).add int_v
lemma mean_affine (x : ℝ) : (∫ p, affine x p) = (x+1)/2 := by
  unfold affine
  rw [integral_add (int_u.const_mul x) int_v, integral_const_mul, mean_u, mean_v]; ring

lemma prepend_emb : MeasurableEmbedding prepend := by
  refine MeasurableEmbedding.of_measurable_inverse (g := fun w ↦ (w 0, tl w))
    prepend_preserving.measurable ?_ (by fun_prop) (fun _ ↦ rfl)
  have h : Function.Surjective prepend := by
    intro w; exact ⟨(w 0,tl w),by funext i; cases i <;> rfl⟩
  rw [h.range_eq]; exact MeasurableSet.univ

/-- Independent uniform coordinates indexed starting at zero. -/
def summand (i : ℕ) (w : Ω) := v (w i) * ∏ j ∈ range i, u (w j)
def Y (w : Ω) := ∑' i, summand i w
/-- W₁ = u(w₀), V₀ = v(w₀). The tail contributes V₁ + W₂ V₂ + … . -/
def Q (w : Ω) := Y (tl w) * u (w 0) - v (w 0)
def qbar := ∫ w, |Q w|

lemma summand_succ (i : ℕ) (p : Box) (w : Ω) :
    summand (i+1) (push p w) = summand i w * u p := by
  simp only [summand,prod_range_succ',push_zero,push_succ,mul_assoc]

lemma summand_nn (i : ℕ) (w : Ω) : 0 ≤ summand i w :=
  mul_nonneg (lo _) (prod_nonneg fun _ _ ↦ lo _)

lemma int_summand (i : ℕ) : Integrable (summand i) := by
  induction i with
  | zero =>
    apply (prepend_preserving.integrable_comp_emb prepend_emb).mp
    simpa [Function.comp_def,prepend,summand] using int_v.comp_fst (volume : Measure Ω)
  | succ i ih =>
    apply (prepend_preserving.integrable_comp_emb prepend_emb).mp
    simpa only [Function.comp_def,prepend,summand_succ,mul_comm] using int_u.mul_prod ih

lemma mean_summand (i : ℕ) : (∫ w, summand i w) = (1/2:ℝ)^i * (1/2) := by
  induction i with
  | zero => rw [fold_tape (int_summand 0)]; simp [summand,mean_v]
  | succ i ih =>
    rw [fold_tape (int_summand _)]
    simp_rw [summand_succ,integral_mul_const,ih,integral_const_mul,mean_u,pow_succ]

lemma Y_nn (w : Ω) : 0 ≤ Y w := tsum_nonneg fun i ↦ summand_nn i w
lemma sum_means : HasSum (fun i ↦ ∫ w, summand i w) 1 := by
  simp_rw [mean_summand]
  convert (hasSum_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_right (1/2)
    using 1
  norm_num

lemma mean_Y : (∫ w, Y w) = 1 := by
  unfold Y
  rw [← integral_tsum_of_summable_integral_norm int_summand]
  · exact sum_means.tsum_eq
  · simp_rw [Real.norm_eq_abs, abs_of_nonneg (summand_nn _ _)]
    exact sum_means.summable

lemma int_Y : Integrable Y := by
  by_contra h
  have := mean_Y
  rw [integral_undef h] at this
  norm_num at this

lemma ae_series : ∀ᵐ w : Ω, Summable (fun i ↦ summand i w) := by
  let F := fun i w ↦ ENNReal.ofReal (summand i w)
  have mf : ∀ i, Measurable (F i) := by
    intro i; unfold F summand; fun_prop
  have h : (∫⁻ w, ∑' i, F i w) ≠ ⊤ := by
    rw [lintegral_tsum (fun i ↦ (mf i).aemeasurable)]
    have eq (i : ℕ) : (∫⁻ w, F i w) = ENNReal.ofReal (∫ w, summand i w) :=
      (ofReal_integral_eq_lintegral_ofReal (int_summand i) (ae_of_all _ (summand_nn i))).symm
    simp_rw [eq]
    exact sum_means.summable.tsum_ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.ennreal_tsum mf) h] with w hw
  simpa only [F, ENNReal.toReal_ofReal (summand_nn _ _)] using ENNReal.summable_toReal hw.ne

lemma Y_push (p : Box) : ∀ᵐ w : Ω, Y (push p w) = affine (Y w) p := by
  filter_upwards [ae_series] with w hw
  have h : Summable (fun i ↦ summand i (push p w)) := by
    rw [← summable_nat_add_iff 1]
    simpa only [summand_succ] using hw.mul_right (u p)
  unfold Y
  rw [h.tsum_eq_zero_add]
  simp_rw [summand_succ,tsum_mul_right]
  rw [add_comm]
  simp [affine, summand]

lemma int_Q : Integrable Q := by
  apply (prepend_preserving.integrable_comp_emb prepend_emb).mp
  have h : Integrable (fun z : Box × Ω ↦ Y z.2 * u z.1) := by
    rw [show (fun z : Box × Ω ↦ Y z.2 * u z.1) = (fun z ↦ u z.1 * Y z.2)
      from funext fun z ↦ mul_comm _ _]
    exact int_u.mul_prod int_Y
  exact h.sub (int_v.comp_fst _)

lemma qbar_nn : 0 ≤ qbar := integral_nonneg fun _ ↦ abs_nonneg _

end ABT
