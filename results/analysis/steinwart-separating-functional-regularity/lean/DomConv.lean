/- The proof of norm_formula is locally adapted from mathlib’s
   Mathlib/MeasureTheory/Function/LpSeminorm/LpNorm.lean,
   lpNorm_eq_integral_norm_rpow_toReal (Yaël Dillies; Apache-2.0).
   The remaining convergence proofs are written for this note. -/
import Density
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.MonotoneConvergence

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Steinwart
noncomputable section
variable {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
variable (q : ℝ≥0∞) [Fact (1 ≤ q)]

/-- Finite exponent norm formula, following mathlib's
    LpSeminorm/LpNorm.lean, lpNorm_eq_integral_norm_rpow_toReal;
    repeated locally because that module is not in the pinned cache. -/
theorem norm_formula (hq : q ≠ ∞) (f : Lp ℝ q ν) :
    ‖f‖ = (∫ x, ‖f x‖ ^ q.toReal ∂ν) ^ q.toReal⁻¹ := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
  rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hq, ← ENNReal.toReal_rpow,
    ← integral_toReal]
  · simp [← ENNReal.toReal_rpow]
  · simp_rw [← ofReal_norm]
    have hmeas : AEMeasurable (fun x => ‖f x‖) ν := (Lp.aestronglyMeasurable f).norm.aemeasurable
    fun_prop
  · exact .of_forall fun x ↦ ENNReal.rpow_lt_top_of_nonneg (by positivity) (by simp)

theorem dominatedLp (hq : q ≠ ∞)
    (F : ℕ → Lp ℝ q ν) (f G : Lp ℝ q ν)
    (hF : ∀ n, ∀ᵐ x ∂ν, ‖F n x‖ ≤ ‖G x‖)
    (hf : ∀ᵐ x ∂ν, ‖f x‖ ≤ ‖G x‖)
    (hlim : ∀ᵐ x ∂ν, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Tendsto F atTop (𝓝 f) := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
  have hqpos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
  let G' : Lp ℝ q ν := (2:ℝ) • G
  have hgint : Integrable (fun x => (2*‖G x‖)^q.toReal) ν := by
    have hg := (Lp.memLp G').integrable_norm_rpow hq0 hq
    apply hg.congr
    filter_upwards [Lp.coeFn_smul (2:ℝ) G] with x hx
    change ‖G' x‖ ^ q.toReal = (2*‖G x‖)^q.toReal
    change G' x = _ at hx
    rw [hx,Pi.smul_apply,norm_smul]
    norm_num
  have hmeas (n : ℕ) : AEStronglyMeasurable
      (fun x => ‖F n x - f x‖ ^ q.toReal) ν :=
    (Real.continuous_rpow_const hqpos.le).comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable (F n)).sub (Lp.aestronglyMeasurable f)).norm
  have hb (n : ℕ) : ∀ᵐ x ∂ν,
      ‖‖F n x - f x‖ ^ q.toReal‖ ≤ (2*‖G x‖)^q.toReal := by
    filter_upwards [hF n,hf] with x hx hy
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    apply Real.rpow_le_rpow (norm_nonneg _) _ hqpos.le
    linarith [norm_sub_le (F n x) (f x)]
  have hlim0 : ∀ᵐ x ∂ν, Tendsto (fun n => ‖F n x - f x‖ ^ q.toReal) atTop (𝓝 0) := by
    filter_upwards [hlim] with x hx
    have htd : Tendsto (fun n => ‖F n x - f x‖) atTop (𝓝 0) := by
      simpa using (hx.sub (tendsto_const_nhds (x := f x))).norm
    have ht := (Real.continuous_rpow_const hqpos.le).continuousAt.tendsto.comp htd
    simpa [Function.comp_def, Real.zero_rpow hqpos.ne'] using ht
  have hdct := tendsto_integral_of_dominated_convergence
    (f := fun _ => (0:ℝ)) (fun x => (2*‖G x‖)^q.toReal) hmeas hgint hb hlim0
  have hdct' : Tendsto (fun n => ∫ x, ‖F n x - f x‖ ^ q.toReal ∂ν) atTop (𝓝 0) := by
    simpa using hdct
  have ht := (Real.continuous_rpow_const (inv_nonneg.mpr hqpos.le)).continuousAt.tendsto.comp hdct'
  have ht' : Tendsto (fun n => (∫ x, ‖F n x - f x‖ ^ q.toReal ∂ν) ^ q.toReal⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.zero_rpow (inv_ne_zero hqpos.ne')] using ht
  have heq : (fun n => ‖F n - f‖) = fun n => (∫ x, ‖F n x - f x‖ ^ q.toReal ∂ν) ^ q.toReal⁻¹ := by
    funext n
    rw [norm_formula ν q hq]
    congr 1
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (F n) f] with x hx
    rw [hx,Pi.sub_apply]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hp := ht'.eventually (Iio_mem_nhds hε)
  filter_upwards [hp] with n hn
  rw [dist_eq_norm, congrFun heq n]
  exact hn

/-- Order-bounded monotone Lᵠ sequences converge for finite q.
    Derive this using the actual a.e. order and Bochner DCT, rather than importing a
    separate regularity assertion about the separating family. -/
theorem mono_bounded (hq : q ≠ ∞) (F : ℕ → Lp ℝ q ν) (G : Lp ℝ q ν)
    (hmono : Monotone F ∨ Antitone F)
    (h0 : ∀ n, 0 ≤ F n) (hb : ∀ n, F n ≤ G) :
    ∃ f : Lp ℝ q ν, Tendsto F atTop (𝓝 f) := by
  classical
  have hbounds : ∀ᵐ x ∂ν, ∀ n, 0 ≤ F n x ∧ F n x ≤ G x := by
    rw [ae_all_iff]
    intro n
    filter_upwards [(Lp.coeFn_le _ _).2 (h0 n), (Lp.coeFn_le _ _).2 (hb n),
      Lp.coeFn_zero ℝ q ν] with x h₁ h₂ h₃
    change (0 : Lp ℝ q ν) x ≤ F n x at h₁
    rw [h₃] at h₁
    exact ⟨h₁,h₂⟩
  let w : α → ℝ := if Monotone F then fun x => ⨆ n, F n x else fun x => ⨅ n, F n x
  have hseq : ∀ᵐ x ∂ν, Tendsto (fun n => F n x) atTop (𝓝 (w x)) ∧ 0 ≤ w x ∧ w x ≤ G x := by
    by_cases hm : Monotone F
    · have hp : ∀ᵐ x ∂ν, ∀ n m : ℕ, n ≤ m → F n x ≤ F m x := by
        rw [ae_all_iff]
        intro n
        rw [ae_all_iff]
        intro m
        by_cases hn : n ≤ m
        · exact ((Lp.coeFn_le _ _).2 (hm hn)).mono fun x hx _ => hx
        · exact Eventually.of_forall fun _ h => (hn h).elim
      filter_upwards [hbounds,hp] with x hx hy
      have hmon : Monotone (fun n => F n x) := fun n m hnm => hy n m hnm
      have hbd : BddAbove (range (fun n => F n x)) := ⟨G x,by rintro _ ⟨n,rfl⟩; exact (hx n).2⟩
      simp only [w,if_pos hm]
      exact ⟨tendsto_atTop_ciSup hmon hbd, (hx 0).1.trans (le_ciSup hbd 0), ciSup_le (fun n => (hx n).2)⟩
    · have ha : Antitone F := hmono.resolve_left hm
      have hp : ∀ᵐ x ∂ν, ∀ n m : ℕ, n ≤ m → F m x ≤ F n x := by
        rw [ae_all_iff]
        intro n
        rw [ae_all_iff]
        intro m
        by_cases hn : n ≤ m
        · exact ((Lp.coeFn_le _ _).2 (ha hn)).mono fun x hx _ => hx
        · exact Eventually.of_forall fun _ h => (hn h).elim
      filter_upwards [hbounds,hp] with x hx hy
      have hanti : Antitone (fun n => F n x) := fun n m hnm => hy n m hnm
      have hbd : BddBelow (range (fun n => F n x)) := ⟨0,by rintro _ ⟨n,rfl⟩; exact (hx n).1⟩
      simp only [w,if_neg hm]
      exact ⟨tendsto_atTop_ciInf hanti hbd, le_ciInf (fun n => (hx n).1),
        (ciInf_le hbd 0).trans (hx 0).2⟩
  have hmeas : AEStronglyMeasurable w ν :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => Lp.aestronglyMeasurable (F n))
      (hseq.mono (fun _ hx => hx.1))
  have hwbd : ∀ᵐ x ∂ν, ‖w x‖ ≤ ‖G x‖ := by
    filter_upwards [hseq] with x hx
    rw [Real.norm_of_nonneg hx.2.1]
    exact hx.2.2.trans (le_abs_self _)
  have hwmem : MemLp w q ν := (Lp.memLp G).mono hmeas hwbd
  let f := hwmem.toLp w
  refine ⟨f,dominatedLp ν q hq F f G ?_ ?_ ?_⟩
  · intro n
    filter_upwards [hbounds] with x hx
    rw [Real.norm_of_nonneg (hx n).1]
    exact (hx n).2.trans (le_abs_self _)
  · filter_upwards [hwbd,hwmem.coeFn_toLp] with x hx hy
    change f x = w x at hy
    simpa [hy] using hx
  · filter_upwards [hseq,hwmem.coeFn_toLp] with x hx hy
    change f x = w x at hy
    rw [hy]
    exact hx.1

end
end Steinwart
