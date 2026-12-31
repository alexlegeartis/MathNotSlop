import Convolution
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
open scoped ENNReal NNReal Topology
open Filter Set Function MeasureTheory
namespace Junk
noncomputable section

/-- Countable Jensen for the positive part; even if the mixture is infinite
    the toReal left side is zero. In application all are finite almost surely. -/
theorem sl_mix {ι : Type*} (w z : ι → ℝ≥0∞) (B : ℝ) (hb : 0 ≤ B)
    (hw : ∑' i, w i = 1) (hz : ∀ i, z i ≠ ⊤) :
    ENNReal.ofReal (sl B (∑' i, w i * z i).toReal) ≤
      ∑' i, w i * ENNReal.ofReal (sl B (z i).toReal) := by
  have h (i : ι) : z i ≤ ENNReal.ofReal (sl B (z i).toReal) + ENNReal.ofReal B := by
    rw [← ENNReal.ofReal_add (show 0 ≤ sl B (z i).toReal from le_max_right _ _) hb]
    calc
      _ = ENNReal.ofReal (z i).toReal := (ENNReal.ofReal_toReal (hz i)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mp (le_max_left _ _))
  unfold sl
  rw [max_def]
  split
  · simp
  rw [ENNReal.ofReal_sub _ hb]
  apply tsub_le_iff_right.mpr
  refine (ENNReal.ofReal_toReal_le).trans ?_
  have H := ENNReal.tsum_le_tsum (fun i => mul_le_mul_of_nonneg_left (h i) (bot_le : 0 ≤ w i))
  simp_rw [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, hw, one_mul] at H
  exact H

theorem loss_shift_mean {n : ℕ} (μ : Measure (Env n)) (h : Admissible μ)
    (q : Law ℤ) (B : ℝ) (a : Increments n) :
    (∫⁻ W,loss q B (envShift a W) ∂μ)=∫⁻ W,loss q B W ∂μ := by
  rw [← lintegral_map (loss_measurable q B) (shift_measurable a),h.1]

theorem loss_neg_mean {n : ℕ} (μ : Measure (Env n)) [IsProbabilityMeasure μ] (h : Admissible μ)
    (p : Law ℤ) {B : ℝ} (hB : B<0) :
    (∫⁻ W,loss p B W ∂μ)=(∫⁻ W,partition p W ∂μ)+ENNReal.ofReal (-B) := by
  have hf := ae_lt_top (partition_measurable p) (partition_finite_mean μ h p).ne
  calc
    _ = ∫⁻ W, partition p W+ENNReal.ofReal (-B) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hf] with W hW
      unfold loss sl
      rw [max_eq_left (by linarith [ENNReal.toReal_nonneg (a:=partition p W)]),
        sub_eq_add_neg,ENNReal.ofReal_add ENNReal.toReal_nonneg (by linarith),
        ENNReal.ofReal_toReal hW.ne]
    _ = _ := by rw [lintegral_add_right _ measurable_const,lintegral_const]; simp

/-- Full source sufficiency at every horizon for all admissible measures,
    via the actual path convolution and integrated stop-loss Jensen. -/
theorem conv_sufficient (n : ℕ) (p q r : Law ℤ) (hp : ∀ k, p k=conv q r k) :
    Universal n p q := by
  intro μ hμ hAd B
  letI : IsProbabilityMeasure μ := hμ
  by_cases hb : 0≤B
  · have hqf : ∀ᵐ W ∂μ, ∀ b : Increments n, partition q (envShift (pos b) W) ≠ ⊤ := by
      apply ae_all_iff.mpr
      intro b
      have hf := ae_lt_top (partition_measurable q) (partition_finite_mean μ hAd q).ne
      have hf' : ∀ᵐ W ∂μ.map (envShift (pos b)), partition q W≠⊤ := by
        rw [hAd.1]; exact hf.mono (fun _ H => H.ne)
      exact ae_of_ae_map (shift_measurable (pos b)).aemeasurable hf'
    have hpt : ∀ᵐ W ∂μ, loss p B W ≤
        ∑' b : Increments n, pathMass r b*loss q B (envShift (pos b) W) := by
      filter_upwards [hqf] with W hW
      unfold loss
      rw [partition_conv p q r hp]
      exact sl_mix (pathMass r) (fun b => partition q (envShift (pos b) W)) B hb
        (pathMass_total r n) hW
    calc
      _ ≤ ∫⁻ W, ∑' b : Increments n, pathMass r b*loss q B (envShift (pos b) W) ∂μ :=
        lintegral_mono_ae hpt
      _ = ∑' b : Increments n, ∫⁻ W,pathMass r b*loss q B (envShift (pos b) W) ∂μ := by
        rw [lintegral_tsum (f:=fun b W => pathMass r b*loss q B (envShift (pos b) W))
          (fun b => (measurable_const.mul ((loss_measurable q B).comp (shift_measurable (pos b)))).aemeasurable)]
      _ = ∑' b : Increments n, pathMass r b*(∫⁻ W,loss q B W ∂μ) := by
        apply tsum_congr; intro b
        have hm : Measurable (fun W : Env n => loss q B (envShift (pos b) W)) := (loss_measurable q B).comp (shift_measurable (pos b))
        rw [lintegral_const_mul _ hm,loss_shift_mean μ hAd]
      _ = _ := by rw [ENNReal.tsum_mul_right,pathMass_total,one_mul]
  · have hB := lt_of_not_ge hb
    rw [loss_neg_mean μ hAd p hB,loss_neg_mean μ hAd q hB,partition_mean μ hAd p,partition_mean μ hAd q]

end
end Junk

