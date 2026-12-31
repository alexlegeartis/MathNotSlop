import UpperPacket
open scoped ENNReal NNReal Topology BigOperators
open MeasureTheory Filter Set
namespace BCI
noncomputable section
theorem w_ge_N (k : ℕ) : N k ≤ w k := by
  unfold w
  nlinarith only [N_one k,sq_nonneg (N k-1)]
theorem good_sum {β b p t : ℝ} (hp : 0 < p) (hgood : β < p*t ∨ (p*t=β ∧ b=0)) :
    Summable (upperTerm β b p t) := by
  rcases hgood with h | ⟨h,hb⟩
  · have hδ : 0 < t-β/p := by
      have hh := (div_lt_iff₀ hp).2 (by simpa [mul_comm] using h)
      linarith
    obtain ⟨m, hm⟩ := exists_nat_ge ((b/p)/(t-β/p))
    apply (summable_nat_add_iff m).1
    refine ((summable_nat_add_iff m).2 A_sum).of_nonneg_of_le
      (fun i => (upperTerm_pos β b p t (i+m)).le) ?_
    intro i
    have hh : (b/p)/(t-β/p) ≤ w (i+m) := by
      refine hm.trans ?_
      refine le_trans ?_ (w_ge_N (i+m))
      unfold N
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) i]
    have hmul := (div_le_iff₀ hδ).1 hh
    have hprod := mul_le_mul_of_nonneg_right hmul (w_pos (i+m)).le
    unfold A upperTerm
    apply Real.exp_le_exp.mpr
    nlinarith only [hprod]
  · have hu : β/p = t := (div_eq_iff hp.ne').2 (by linarith [mul_comm p t])
    rw [show upperTerm β b p t = A by funext k; unfold upperTerm A; simp [hb,hu]]
    exact A_sum
theorem U_integrable (gauss : GaussianCosIntegral) {β b p t : ℝ}
    (hβ : 0 < β) (hb : 0 ≤ b) (hp : 1 ≤ p) (ht : 0 ≤ t)
    (hgood : β < p*t ∨ (p*t=β ∧ b=0)) :
    LP p (U β b t) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let C := upperC β p t
  let v : ℕ → ℝ := fun k => C*upperTerm β b p t k
  have hvs : Summable v := (good_sum hp0 hgood).mul_left _
  have hv : ∀ k, 0 ≤ v k := fun k => by dsimp [v,C]; positivity [upperC_pos (β:=β) hp0 ht,upperTerm_pos β b p t k]
  have hnorm (n : ℕ) : eLpNorm (∑ k ∈ Finset.range n, u β b t k) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (∑' k, v k) := by
    refine (eLpNorm_sum_le (fun k _ => (continuous_u β b t k).aestronglyMeasurable) (by simpa using ENNReal.ofReal_le_ofReal hp)).trans ?_
    calc
      _ ≤ ∑ k ∈ Finset.range n, ENNReal.ofReal (v k) := Finset.sum_le_sum fun k _ => upper_packet gauss hβ hb hp0 ht k
      _ = ENNReal.ofReal (∑ k ∈ Finset.range n, v k) := (ENNReal.ofReal_sum_of_nonneg fun k _ => hv k).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (hvs.sum_le_tsum _ (fun k _ => hv k))
  have hl : ∀ᵐ x ∂volume, Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, u β b t k) x) atTop (𝓝 (U β b t x)) := by
    apply ae_of_all
    intro x
    simpa only [Finset.sum_apply,U] using (u_summable β b t x ht).tendsto_sum_tsum_nat
  have h := Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hnorm)
    (fun n => (show Continuous (∑ k ∈ Finset.range n, u β b t k) from by
      rw [show (∑ k ∈ Finset.range n, u β b t k) = (fun x => ∑ k ∈ Finset.range n, u β b t k x) by funext x; simp]
      exact continuous_finsetSum (Finset.range n) (fun k _ => continuous_u β b t k)).aestronglyMeasurable) hl
  exact ⟨(continuous_U β b t ht).aestronglyMeasurable, h.trans_lt ENNReal.ofReal_lt_top⟩
end
end BCI
