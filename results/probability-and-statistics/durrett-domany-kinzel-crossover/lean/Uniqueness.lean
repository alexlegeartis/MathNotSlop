import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecificLimits.Basic
namespace DK
open MeasureTheory Set Filter
open scoped ENNReal Topology
variable {α β σ : Type*} [MeasurableSpace α] [MeasurableSpace β] [Countable σ]
variable {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
lemma marginal_step (X : ℕ → α → σ)
    (hm : ∀ t s, MeasurableSet {ω | X t ω = s}) (t : ℕ) (b : σ) :
    μ {ω | X (t+1) ω = b} = ∑' a : σ,
       ENNReal.ofReal (μ.real {ω | X t ω = a ∧ X (t+1) ω = b}) := by
  let E := fun a : σ => {ω | X t ω = a ∧ X (t+1) ω = b}
  have hs : {ω | X (t+1) ω = b} = ⋃ a, E a := by ext ω; simp [E]
  have hd : Pairwise (fun a b => Disjoint (E a) (E b)) := by
    intro i j h
    exact Set.disjoint_left.mpr fun _ hi hj => h (hi.1.symm.trans hj.1)
  rw [hs,measure_iUnion hd (fun a => (hm t a).inter (hm (t+1) b))]
  apply tsum_congr
  intro a
  exact (ENNReal.ofReal_toReal (measure_ne_top μ (E a))).symm
lemma marginal_unique (X : ℕ → α → σ) (Y : ℕ → β → σ)
    (hx : ∀ t s, MeasurableSet {ω | X t ω = s})
    (hy : ∀ t s, MeasurableSet {ω | Y t ω = s})
    (K : σ → σ → ℝ)
    (h0 : ∀ s, μ.real {ω | X 0 ω = s} = ν.real {ω | Y 0 ω = s})
    (px : ∀ t a b, μ.real {ω | X t ω = a ∧ X (t+1) ω = b} =
      μ.real {ω | X t ω = a} * K a b)
    (py : ∀ t a b, ν.real {ω | Y t ω = a ∧ Y (t+1) ω = b} =
      ν.real {ω | Y t ω = a} * K a b)
    (t : ℕ) (s : σ) : μ.real {ω | X t ω = s} = ν.real {ω | Y t ω = s} := by
  induction t generalizing s with
  | zero => exact h0 _
  | succ t ih =>
    unfold Measure.real
    rw [marginal_step X hx t s,marginal_step Y hy t s]
    congr 1
    apply tsum_congr
    intro a
    rw [px,py,ih]
lemma survival_vanish (X : ℕ → α → σ) (Y : ℕ → β → σ) (dead : σ)
    (hx : ∀ t s, MeasurableSet {ω | X t ω = s})
    (hy : ∀ t s, MeasurableSet {ω | Y t ω = s})
    (h : ∀ t, μ.real {ω | X t ω = dead} = ν.real {ω | Y t ω = dead})
    (T : ℕ) (decay : ∀ n : ℕ, μ.real {ω | X (n*T) ω ≠ dead} ≤ (1/2:ℝ)^n) :
    ν.real {ω | ∀ t, Y t ω ≠ dead} = 0 := by
  have ht : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine le_antisymm (ge_of_tendsto ht (Eventually.of_forall fun n => ?_)) ENNReal.toReal_nonneg
  apply le_trans (measureReal_mono (μ:=ν) (show {ω | ∀ t, Y t ω ≠ dead} ⊆
      {ω | Y (n*T) ω = dead}ᶜ from fun _ hω => hω _))
  have d : μ.real {ω | X (n*T) ω = dead}ᶜ ≤ (1/2:ℝ)^n := decay n
  rw [probReal_compl_eq_one_sub (hx _ _),h] at d
  rw [probReal_compl_eq_one_sub (hy _ _)]
  exact d
end DK
