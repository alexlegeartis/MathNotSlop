import Radii
import Mathlib.Analysis.Normed.Algebra.Spectrum
open Set Filter Finset Polynomial
open scoped ENNReal NNReal Topology
namespace Bourhim
noncomputable section

/-- Submultiplicativity turns a bound at a single positive index into
an exponential majorant, by inductively removing that index. -/
lemma exp_bound_single {a : ℕ→ℝ} (ha : ∀ n,0≤a n)
    (hmul : ∀ i j,a (i+j)≤a i*a j) {k : ℕ} (hk : 0<k)
    {t : ℝ} (ht : 0<t) (htk : a k≤t^k) : ExpBound a t := by
  let f : ℕ→ℝ := fun n=>a n/t^n
  obtain ⟨C,hC⟩ := (Set.Finite.bddAbove ((Finset.range k).finite_toSet.image f))
  let B := max 1 C
  have hB : 0<B := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨ht,B,hB,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n<k
    · have h : a n/t^n≤C := hC ⟨n,Finset.mem_range.mpr hn,rfl⟩
      exact (div_le_iff₀ (pow_pos ht _)).mp (h.trans (le_max_right _ _))
    · have hn' : n-k<n := Nat.sub_lt (hk.trans_le (le_of_not_gt hn)) hk
      calc
        a n = a ((n-k)+k) := by rw [Nat.sub_add_cancel (le_of_not_gt hn)]
        _ ≤ a (n-k)*a k := hmul _ _
        _ ≤ (B*t^(n-k))*t^k := mul_le_mul (ih _ hn') htk (ha _) (by positivity)
        _ = B*t^n := by rw [mul_assoc,← pow_add,Nat.sub_add_cancel (le_of_not_gt hn)]

theorem rate_limit_submultiplicative {a : ℕ→ℝ} (ha : ∀ n,0≤a n)
    (hg : RateGood a) (hmul : ∀ i j,a (i+j)≤a i*a j) :
    Tendsto (root a) atTop (𝓝 (rate a)) := by
  have hlow (n : ℕ) (hn : 0<n) : rate a≤root a n := by
    by_contra! h
    obtain ⟨t,ht,ht'⟩ := exists_between h
    have ht0 : 0<t := (root_nonneg ha n).trans_lt ht
    exact (not_le_of_gt ht') (rate_le (exp_bound_single ha hmul hn ht0 ((root_le_iff ha hn ht0.le).mp ht.le)))
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventual_exp hg (show rate a<rate a+ε/2 by linarith),eventually_gt_atTop (0:ℕ)] with n hn hn0
  have ht : 0≤rate a+ε/2 := by linarith [rate_nonneg hg]
  have hupper := (root_le_iff ha hn0 ht).mpr hn
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (hlow n hn0))]
  linarith

namespace Weights
theorem r_limit (W : Weights) :
    Tendsto (root (fun n=>‖W.S^n‖)) atTop (𝓝 W.r) := by
  apply rate_limit_submultiplicative (fun _=>norm_nonneg _) W.r_good
  intro i j
  rw [pow_add]
  exact norm_mul_le _ _
/-- The known ordinary disk formula also identifies the actual
mathlib spectral radius, not just an abstract growth parameter. -/
theorem r_spectralRadius (W : Weights) (sp : SpectrumInput) :
    spectralRadius ℂ W.S=ENNReal.ofReal W.r := by
  unfold spectralRadius
  apply le_antisymm
  · apply iSup₂_le
    intro z hz
    rw [disk_spectrum sp W,Metric.mem_closedBall,dist_zero_right] at hz
    change ‖z‖ₑ≤ENNReal.ofReal W.r
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hz
  · have hmem : (W.r:ℂ)∈spectrum ℂ W.S := by
      rw [disk_spectrum sp W,Metric.mem_closedBall,dist_zero_right,
        Complex.norm_real,Real.norm_of_nonneg W.r_nonneg]
    have h : ((‖(W.r:ℂ)‖₊):ℝ≥0∞) ≤ ⨆ z∈spectrum ℂ W.S, (‖z‖₊:ℝ≥0∞) :=
      le_iSup₂ (α:=ℝ≥0∞) (W.r:ℂ) hmem
    change ‖(W.r:ℂ)‖ₑ≤_ at h
    rw [← ofReal_norm,Complex.norm_real,Real.norm_of_nonneg W.r_nonneg] at h
    exact h
theorem r_spectralRadius_toReal (W : Weights) (sp : SpectrumInput) :
    (spectralRadius ℂ W.S).toReal=W.r := by
  rw [W.r_spectralRadius sp,ENNReal.toReal_ofReal W.r_nonneg]
end Weights
end
end Bourhim
