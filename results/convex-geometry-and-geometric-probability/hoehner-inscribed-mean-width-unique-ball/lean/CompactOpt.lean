import Cells
namespace Hoehner
open MeasureTheory Set Metric
open scoped RealInnerProductSpace InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {N : ℕ} [NeZero N]
lemma support_max (K : Body E) (u : E) :
    ∃ x ∈ K.carrier, ⟪x,u⟫_ℝ = support K u := by
  have hc : Continuous (fun x:E => ⟪x,u⟫_ℝ) := continuous_id.inner continuous_const
  obtain ⟨x,hx,hh⟩ := K.compact.exists_isMaxOn K.nonempty hc.continuousOn
  refine ⟨x,hx,?_⟩
  symm
  exact IsGreatest.csSup_eq ⟨⟨x,hx,rfl⟩,by rintro _ ⟨y,hy,rfl⟩; exact hh hy⟩
lemma support_ge (K : Body E) {x : E} (hx : x ∈ K.carrier) (u : E) :
    ⟪x,u⟫_ℝ ≤ support K u := by
  apply le_csSup _ (mem_image_of_mem _ hx)
  exact (K.compact.image (continuous_id.inner continuous_const)).bddAbove
lemma support_lip (K : Body E) {C : ℝ} (hb : ∀ x ∈ K.carrier, ‖x‖ ≤ C) (u v : E) :
    |support K u - support K v| ≤ C * ‖u-v‖ := by
  have H (s t : E) : support K s - support K t ≤ C * ‖s-t‖ := by
    obtain ⟨x,hx,he⟩ := support_max K s
    rw [← he]
    apply le_trans (sub_le_sub_left (support_ge K hx t) _)
    rw [← inner_sub_right]
    exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hb x hx) (norm_nonneg _)))
  have h := H v u
  rw [norm_sub_rev] at h
  exact abs_le.mpr ⟨by linarith,H u v⟩

variable (σ : Measure (U E)) [IsProbabilityMeasure σ]
lemma tuple_side (a b : Fin N → E) : polyMean σ a - polyMean σ b ≤ ‖a-b‖ := by
  unfold polyMean
  rw [← integral_sub (score_int σ a) (score_int σ b)]
  have H (u : U E) : score a u - score b u ≤ ‖a-b‖ := by
    obtain ⟨i,hi⟩ := score_attains a u
    rw [← hi]
    apply le_trans (sub_le_sub_left (score_ge b u i) _)
    rw [← inner_sub_left]
    have hh := (le_abs_self _).trans (abs_real_inner_le_norm (a i-b i) (u:E))
    rw [unit_norm,mul_one] at hh
    exact hh.trans (norm_le_pi_norm (a-b) i)
  simpa using integral_mono ((score_int σ a).sub (score_int σ b))
    (integrable_const (μ:=σ) ‖a-b‖) H

lemma tuple_cont : Continuous (fun a : Fin N → E => polyMean σ a) := by
  apply LipschitzWith.continuous (K:=1)
  apply LipschitzWith.of_dist_le_mul
  intro a b
  simp only [Real.dist_eq,dist_eq_norm,NNReal.coe_one,one_mul]
  have h := tuple_side σ b a
  rw [norm_sub_rev] at h
  exact abs_le.mpr ⟨by linarith,tuple_side σ a b⟩

lemma opt_exists (K : Body E) (n : ℕ) [NeZero n] :
    ∃ a ∈ feasible K n, polyMean σ a = optimum σ K n := by
  have hc : IsCompact (feasible K n) :=
    isCompact_pi_infinite (s:=fun _ : Fin n => K.carrier) (fun _ => K.compact)
  obtain ⟨x,hx⟩ := K.nonempty
  obtain ⟨a,ha,hh⟩ := hc.exists_isMaxOn (show (feasible K n).Nonempty from
    ⟨fun _ => x,fun _ => hx⟩) (tuple_cont σ).continuousOn
  refine ⟨a,ha,?_⟩
  symm
  exact IsGreatest.csSup_eq ⟨⟨a,ha,rfl⟩,by rintro _ ⟨b,hb,rfl⟩; exact hh hb⟩
end Hoehner
