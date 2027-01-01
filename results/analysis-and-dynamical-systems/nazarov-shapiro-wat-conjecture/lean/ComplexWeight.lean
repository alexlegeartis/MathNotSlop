import Weighted
open MeasureTheory Filter
open scoped ENNReal Topology
namespace WAT
lemma complex_weight_decay
    (rl : ∀ ν : Measure ℝ, IsFiniteMeasure ν → ν ≪ volume →
      Tendsto (moment ν) atTop (𝓝 0))
    {μ : Measure ℝ} [IsFiniteMeasure μ] {a : ℝ → ℝ} {g : ℝ → ℂ}
    (ha : Measurable a) (hac : μ.map a ≪ volume)
    (hg : Measurable g) (hg1 : ∀ t, ‖g t‖ ≤ 1) :
    Tendsto (fun n : ℕ => ∫ t, g t * cis (-(a t))^n ∂μ) atTop (𝓝 0) := by
  let F (f : ℝ → ℝ) (n : ℕ) (t : ℝ) := (f t : ℂ) * cis (-(a t))^n
  have intF (f : ℝ → ℝ) (hf : Measurable f) (h : ∀ t, |f t| ≤ 1) (n : ℕ) :
      Integrable (F f n) μ := by
    refine Integrable.of_bound (by unfold F; exact
      (((Complex.continuous_ofReal.measurable.comp hf)).mul ((cis_cont.measurable.comp ha.neg).pow_const n)).aestronglyMeasurable) 1 ?_
    exact Eventually.of_forall fun t => by simpa [F,norm_mul,norm_pow,cis_norm] using h t
  have realF (f : ℝ → ℝ) (hf : Measurable f) (h : ∀ t, |f t| ≤ 1) :
      Tendsto (fun n => ∫ t, F f n t ∂μ) atTop (𝓝 0) := by
    let p : ℝ → ℝ := fun t => max (f t) 0
    let q : ℝ → ℝ := fun t => max (-f t) 0
    have mp : Measurable p := hf.max measurable_const
    have mq : Measurable q := hf.neg.max measurable_const
    have hp (t) : p t ≤ 1 := max_le (le_trans (le_abs_self _) (h t)) zero_le_one
    have hq (t) : q t ≤ 1 := max_le (le_trans (neg_le_abs _) (h t)) zero_le_one
    have H := (positive_weight_decay rl ha hac mp (fun _ => le_max_right _ _) hp).sub
      (positive_weight_decay rl ha hac mq (fun _ => le_max_right _ _) hq)
    rw [sub_zero] at H
    refine H.congr' (Eventually.of_forall fun n => ?_)
    change (∫ t, F p n t ∂μ) - (∫ t, F q n t ∂μ) = _
    rw [← integral_sub (intF p mp (fun t => by rw [abs_of_nonneg (show 0 ≤ p t from le_max_right _ _)]; exact hp t) n)
      (intF q mq (fun t => by rw [abs_of_nonneg (show 0 ≤ q t from le_max_right _ _)]; exact hq t) n)]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    have e : p t - q t = f t := by simp only [p,q,max_def] <;> split_ifs <;> linarith
    simp only [F,← sub_mul,← Complex.ofReal_sub,e]
  have mr := Complex.continuous_re.measurable.comp hg
  have mi := Complex.continuous_im.measurable.comp hg
  have br (t) := (Complex.abs_re_le_norm (g t)).trans (hg1 t)
  have bi (t) := (Complex.abs_im_le_norm (g t)).trans (hg1 t)
  have H := (realF _ mr br).add ((realF _ mi bi).const_mul Complex.I)
  rw [mul_zero,add_zero] at H
  refine H.congr' (Eventually.of_forall fun n => ?_)
  rw [← integral_const_mul, ← integral_add (intF _ mr br n) ((intF _ mi bi n).const_mul _)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp [F,Function.comp_def]
  conv_rhs => lhs; rw [← Complex.re_add_im (g t)]
  ring
end WAT
