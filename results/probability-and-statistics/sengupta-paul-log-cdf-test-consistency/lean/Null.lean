import TestLaw
import NullStat
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
namespace SP
noncomputable section
def nullQ (p u : ℝ) := max 0 (1-Real.log u/Real.log p)
lemma nullQ_meas (p : ℝ) : Measurable (nullQ p) :=
  measurable_const.max (measurable_const.sub (Real.measurable_log.div_const _))
lemma nullQ_mono {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) : MonotoneOn (nullQ p) (Ioo 0 1) := by
  intro a ha b hb hab
  unfold nullQ
  apply max_le_max le_rfl
  have hl := Real.log_le_log ha.1 hab
  have hlog := Real.log_neg hp.1 hp.2
  have H : Real.log b/Real.log p ≤ Real.log a/Real.log p := by
    simpa only [div_eq_mul_inv] using mul_le_mul_of_nonpos_right hl (inv_nonpos.mpr hlog.le)
  linarith
lemma nullQ_aff {p u : ℝ} (hp : p∈Ioo (0:ℝ) 1) (hu : p < u) :
    nullQ p u = 1-Real.log u/Real.log p := by
  unfold nullQ
  apply max_eq_right
  have H := Real.log_lt_log hp.1 hu
  have hlog := Real.log_neg hp.1 hp.2
  have J : Real.log u/Real.log p < 1 := (div_lt_one_of_neg hlog).2 H
  linarith

def nullLaw (p : ℝ) := U.map (nullQ p)
instance (p : ℝ) : IsProbabilityMeasure (nullLaw p) :=
  Measure.isProbabilityMeasure_map (nullQ_meas p).aemeasurable

def nullD (p : ℝ) (w : ℕ→ℕ→ℝ) (n : ℕ) := D (nullQ p) w n
lemma null_match {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) {ω : Ω} (hω : ∀ i, 0 < ω i)
    {n : ℕ} (h : 0 < n) (hu : p < uni ω n 1) (w : ℕ→ℕ→ℝ) :
    nullD p w n ω = B w n ω := by
  let a := -1/Real.log p
  let b := 1+Real.log (gamma ω (n+1))/Real.log p
  have ha : a≠0 := div_ne_zero (by norm_num) (Real.log_neg hp.1 hp.2).ne
  have hap : 0 < a := div_pos_of_neg_of_neg (by norm_num) (Real.log_neg hp.1 hp.2)
  have he : ∀ l, 0 < l → l ≤ n → nullQ p (uni ω n l) = a*xarr ω l+b := by
    intro l hl hln
    have H := hu.trans_le ((uni_mono hω n).monotone (show 1 ≤ l by omega))
    rw [nullQ_aff hp H,uni,Real.log_div (gamma_pos hω hl).ne' (gamma_pos hω (by omega)).ne']
    dsimp [a,b,xarr]; ring
  unfold nullD D B
  rw [test_congr (w n) he,test_strict]
  · have H := stat_transform n (xarr ω) logRank (w n) (b := b) (c := 0) ha
    simpa only [add_zero] using H
  · intro i j hi hij hjn
    linarith [mul_lt_mul_of_pos_left (xarr_mono hω i j hi hij) hap]
lemma null_ae_match (w : ℕ→ℕ→ℝ) {n : ℕ} (hn : 0 < n) :
    ∀ᵐ ω ∂μ, ∀ᶠ p : ℝ in 𝓝[>] 0, nullD p w n ω = B w n ω := by
  filter_upwards [eval_pos] with ω hw
  have H : 0 < uni ω n 1 := uni_pos hw (by omega)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds H)] with p hp hp1 hp2
  exact null_match ⟨hp,hp1⟩ hw hn hp2 w
lemma null_tail_limit (w : ℕ→ℕ→ℝ) {n : ℕ} (hn : 0 < n) (a : ℝ) :
    Tendsto (fun p : ℝ => Cut.tail μ (nullD p w n) a) (𝓝[>] 0) (𝓝 (Cut.tail μ (B w n) a)) := by
  apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (𝓝[>] (0:ℝ))
    (measurableSet_lt measurable_const (B_meas w n))
    (fun p => measurableSet_lt measurable_const (D_meas (nullQ_meas p) w n))
  filter_upwards [null_ae_match w hn] with ω hw
  filter_upwards [hw] with p hp
  change (a < nullD p w n ω ↔ a < B w n ω)
  rw [hp]
end
end SP
