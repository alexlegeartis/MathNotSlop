import Progressions
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

namespace Erd980

open Filter Finset
open scoped Topology BigOperators

variable {μ : ℕ → ℕ → ℝ} {ρ w mom : ℕ → ℝ} {B : ℝ}

lemma density_nonneg (hμ : ∀ X m, 0 ≤ μ X m)
    (hlim : ∀ m, Tendsto (fun X => μ X m) atTop (𝓝 (ρ m))) : ∀ m, 0 ≤ ρ m := by
  intro m
  exact ge_of_tendsto (hlim m) (Eventually.of_forall fun X => hμ X m)

/-- The uniform moment bound is inherited by the pointwise density. -/
lemma density_moment (hμ : ∀ X m, 0 ≤ μ X m) (hmom : ∀ m, 0 ≤ mom m)
    (hlim : ∀ m, Tendsto (fun X => μ X m) atTop (𝓝 (ρ m)))
    (hs : ∀ X, Summable (fun m => μ X m * mom m))
    (hBound : ∀ᶠ X in atTop, (∑' m, μ X m * mom m) ≤ B) :
    Summable (fun m => ρ m * mom m) ∧ (∑' m, ρ m * mom m) ≤ B := by
  have hn : ∀ m, 0 ≤ ρ m * mom m := fun m => mul_nonneg (density_nonneg hμ hlim m) (hmom m)
  have hsle : ∀ S : Finset ℕ, ∑ m ∈ S, ρ m * mom m ≤ B := by
    intro S
    apply le_of_tendsto (show Tendsto (fun X => ∑ m ∈ S, μ X m * mom m) atTop
      (𝓝 (∑ m ∈ S, ρ m * mom m)) from tendsto_finsetSum S (fun m _ => (hlim m).mul_const _))
    filter_upwards [hBound] with X hX
    exact ((hs X).sum_le_tsum S (fun m _ => mul_nonneg (hμ X m) (hmom m))).trans hX
  exact ⟨summable_of_sum_le hn hsle, Real.tsum_le_of_sum_le hn hsle⟩

/-- If w is eventually small compared to a weight with finite moment, its sum exists. -/
lemma summable_weight {a : ℕ → ℝ} (ha : ∀ m, 0 ≤ a m) (hw : ∀ m, 0 ≤ w m)
    (hmom : Summable (fun m => a m * mom m))
    (hsmall : ∃ N, ∀ m ≥ N, w m ≤ mom m) : Summable (fun m => a m * w m) := by
  obtain ⟨N, hN⟩ := hsmall
  rw [← summable_nat_add_iff N]
  apply Summable.of_nonneg_of_le (fun m => mul_nonneg (ha _) (hw _))
    (fun m => mul_le_mul_of_nonneg_left (hN _ (by omega)) (ha (m+N)))
  exact (summable_nat_add_iff N).mpr hmom

lemma tail_bound {a : ℕ → ℝ} {δ : ℝ} {N : ℕ}
    (ha : ∀ m, 0 ≤ a m) (hmom : ∀ m, 0 ≤ mom m)
    (hw : ∀ m, 0 ≤ w m) (hδ : 0 ≤ δ)
    (hsmall : ∀ m ≥ N, w m ≤ δ * mom m)
    (hsw : Summable (fun m => a m * w m))
    (hsm : Summable (fun m => a m * mom m))
    (hB : (∑' m, a m * mom m) ≤ B) :
    0 ≤ (∑' m, a (m+N) * w (m+N)) ∧ (∑' m, a (m+N) * w (m+N)) ≤ δ * B := by
  have hsm' : Summable (fun m => a (m+N) * mom (m+N)) := (summable_nat_add_iff N).mpr hsm
  have hsw' : Summable (fun m => a (m+N) * w (m+N)) := (summable_nat_add_iff N).mpr hsw
  have htail : (∑' m, a (m+N) * mom (m+N)) ≤ B := by
    have hh := hsm.sum_add_tsum_nat_add N
    have hpos : 0 ≤ ∑ m ∈ range N, a m * mom m := sum_nonneg (fun m _ => mul_nonneg (ha m) (hmom m))
    linarith
  refine ⟨tsum_nonneg (fun m => mul_nonneg (ha _) (hw _)), ?_⟩
  calc
   _ ≤ ∑' m, δ * (a (m+N) * mom (m+N)) := hsw'.tsum_le_tsum
      (fun m => by rw [← mul_assoc, mul_comm δ, mul_assoc]; exact mul_le_mul_of_nonneg_left (hsmall _ (by omega)) (ha _))
      (hsm'.mul_left δ)
   _ = δ * (∑' m, a (m+N) * mom (m+N)) := tsum_mul_left
   _ ≤ δ * B := mul_le_mul_of_nonneg_left htail hδ

/-- Uniform integrability from a strictly higher moment. This proof uses finite
truncations and two uniform tails, not a uniform-in-pattern prime-density input. -/
theorem weighted_limit (hμ : ∀ X m, 0 ≤ μ X m) (hmom : ∀ m, 0 ≤ mom m)
    (hw : ∀ m, 0 ≤ w m) (hB : 0 ≤ B)
    (hlim : ∀ m, Tendsto (fun X => μ X m) atTop (𝓝 (ρ m)))
    (hs : ∀ X, Summable (fun m => μ X m * mom m))
    (hBound : ∀ᶠ X in atTop, (∑' m, μ X m * mom m) ≤ B)
    (hsmall : ∀ δ > 0, ∃ N, ∀ m ≥ N, w m ≤ δ * mom m) :
    Summable (fun m => ρ m * w m) ∧
      Tendsto (fun X => ∑' m, μ X m * w m) atTop (𝓝 (∑' m, ρ m * w m)) := by
  have hρ := density_nonneg hμ hlim
  obtain ⟨hρm, hρB⟩ := density_moment hμ hmom hlim hs hBound
  have hsmall' : ∃ N, ∀ m ≥ N, w m ≤ mom m := by
    simpa using hsmall 1 zero_lt_one
  have hρw := summable_weight hρ hw hρm hsmall'
  have hXw : ∀ X, Summable (fun m => μ X m * w m) :=
    fun X => summable_weight (hμ X) hw (hs X) hsmall'
  refine ⟨hρw, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / (3*(B+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδB : δ * B < ε/3 := by
    dsimp [δ]
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity : 0 < 3*(B+1)) (by norm_num : (0:ℝ)<3)]
    nlinarith
  obtain ⟨N,hN⟩ := hsmall δ hδ
  have htailρ := tail_bound hρ hmom hw hδ.le hN hρw hρm hρB
  have hlimN : Tendsto (fun X => ∑ m ∈ range N, μ X m * w m) atTop
      (𝓝 (∑ m ∈ range N, ρ m * w m)) :=
    tendsto_finsetSum _ (fun m _ => (hlim m).mul_const _)
  have hclose := (Metric.tendsto_nhds.mp hlimN) (ε/3) (by positivity)
  filter_upwards [hBound,hclose] with X hXB hXC
  have htailX := tail_bound (hμ X) hmom hw hδ.le hN (hXw X) (hs X) hXB
  rw [← (hXw X).sum_add_tsum_nat_add N, ← hρw.sum_add_tsum_nat_add N, Real.dist_eq]
  rw [Real.dist_eq] at hXC
  apply abs_lt.mpr
  obtain ⟨hlo,hhi⟩ := abs_lt.mp hXC
  constructor <;> linarith [htailρ.1, htailρ.2, htailX.1, htailX.2]

/-- The source's exact tail exponent, valid for every 0<s<2. -/
lemma power_small (s : ℝ) (hs : s < 2) :
    ∀ δ > 0, ∃ N : ℕ, ∀ m ≥ N, (m : ℝ)^s ≤ δ * (m : ℝ)^2 := by
  intro δ hδ
  have hlim : Tendsto (fun m : ℕ => (m:ℝ)^(s-2)) atTop (𝓝 0) := by
    simpa only [neg_sub, Function.comp_def] using (tendsto_rpow_neg_atTop (sub_pos.mpr hs)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := (eventually_atTop.mp ((tendsto_order.mp hlim).2 δ hδ))
  refine ⟨max N 1, fun m hm => ?_⟩
  have hmpos : (0:ℝ) < m := by exact_mod_cast (show 0<m by omega)
  have h := hN m (by omega)
  rw [Real.rpow_sub hmpos, Real.rpow_two] at h
  exact le_of_lt ((div_lt_iff₀ (by positivity : (0:ℝ)<(m:ℝ)^2)).mp h)

lemma one_small : ∀ δ > 0, ∃ N : ℕ, ∀ m ≥ N, (1:ℝ) ≤ δ * (m:ℝ)^2 := by
  simpa only [Real.rpow_zero] using power_small 0 (by norm_num)

end Erd980
