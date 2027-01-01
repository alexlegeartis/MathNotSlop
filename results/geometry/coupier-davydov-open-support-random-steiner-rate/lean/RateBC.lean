import Tail
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.PSeries
open MeasureTheory Filter
open scoped ENNReal

theorem dyadic_rate_bc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (E : ℕ → Ω → ℝ) (N : ℕ → ℕ) (δ : ℕ → ℝ)
    (mono : ∀ᵐ ω ∂μ, Antitone fun n => E n ω)
    (tail : ∀ j : ℕ, 0 < j →
      μ {ω | δ j ≤ E (N j) ω} ≤ ENNReal.ofReal (1 / (j : ℝ)^2)) :
    ∀ᵐ ω ∂μ, ∀ᶠ j in atTop, ∀ n ≥ N j, E n ω < δ j := by
  let s := fun i : ℕ => {ω | δ (i+1) ≤ E (N (i+1)) ω}
  have hs : Summable (fun i : ℕ => 1 / ((↑(i+1 : ℕ)) : ℝ)^2) :=
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ))).comp_injective
      (show Function.Injective (fun n : ℕ => n+1) from Nat.succ_injective)
  have ht : (∑' i, μ (s i)) ≠ ∞ :=
    ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum (fun i => tail (i+1) (Nat.succ_pos i)))
      (lt_top_iff_ne_top.mpr hs.tsum_ofReal_ne_top))
  filter_upwards [mono, ae_eventually_notMem (s := s) ht] with ω hm hw
  obtain ⟨k,hk⟩ := eventually_atTop.1 hw
  refine eventually_atTop.2 ⟨k+1, ?_⟩
  rintro (_|j) hj n hn
  · exact False.elim (Nat.not_succ_le_zero _ hj)
  · exact (hm hn).trans_lt (lt_of_not_ge (hk j (Nat.le_of_succ_le_succ hj)))
