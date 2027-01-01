import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
namespace Katona
open Set MeasureTheory Filter
open scoped ENNReal
variable {X : Type} [MeasurableSpace X]
structure Cover (μ : Measure X) (E : Set (X × X)) (ρ : ℝ≥0∞) where
  I : Type
  cnt : Countable I
  A : I → Set X
  B : I → Set X
  ma : ∀ i, MeasurableSet (A i)
  mb : ∀ i, MeasurableSet (B i)
  sq : ∀ i, μ (A i) = μ (B i)
  small : ∀ i, μ (A i) ≤ ρ
  covers : E ⊆ ⋃ i, A i ×ˢ B i
noncomputable def cost {μ : Measure X} {E : Set (X × X)} {ρ : ℝ≥0∞}
    (C : Cover μ E ρ) (α : ℝ) : ℝ≥0∞ := ∑' i, (μ (C.A i))^α
noncomputable def lamR (μ : Measure X) (E : Set (X × X)) (α : ℝ) (ρ : ℝ≥0∞) :=
  sInf (Set.range fun C : Cover μ E ρ => cost C α)
noncomputable def lam (μ : Measure X) (E : Set (X × X)) (α : ℝ) :=
  ⨆ ρ : {r : ℝ≥0∞ // 0 < r}, lamR μ E α ρ
theorem lamR_le {μ : Measure X} {E : Set (X × X)} {ρ : ℝ≥0∞}
    (C : Cover μ E ρ) (α : ℝ) : lamR μ E α ρ ≤ cost C α :=
  sInf_le (mem_range_self C)
theorem lam_lower {μ : Measure X} {E : Set (X × X)} {ρ M K : ℝ≥0∞}
    (ν : Measure (X × X)) (hρ : 0 < ρ) (hK : K ≠ ∞) (hK0 : K ≠ 0)
    (hM : M ≤ ν E)
    (h : ∀ A B : Set X, MeasurableSet A → MeasurableSet B →
      μ A = μ B → μ A ≤ ρ → ν (A ×ˢ B) ≤ K * μ A)
    (α : ℝ) (ha : α ≤ 1) (hr : ρ ≤ 1) :
    M / K ≤ lam μ E α := by
  apply le_trans _ (le_iSup (fun ρ : {r : ℝ≥0∞ // 0 < r} => lamR μ E α ρ) ⟨ρ,hρ⟩)
  unfold lamR
  apply le_sInf
  rintro _ ⟨C,rfl⟩
  letI : Countable C.I := C.cnt
  have H : M ≤ K * cost C α := calc
    M ≤ ν E := hM
    _ ≤ ν (⋃ i, C.A i ×ˢ C.B i) := measure_mono C.covers
    _ ≤ ∑' i, ν (C.A i ×ˢ C.B i) := measure_iUnion_le _
    _ ≤ ∑' i, K * (μ (C.A i))^α := ENNReal.tsum_le_tsum fun i => by
      apply (h _ _ (C.ma i) (C.mb i) (C.sq i) (C.small i)).trans
      gcongr
      simpa only [ENNReal.rpow_one] using ENNReal.rpow_le_rpow_of_exponent_ge ((C.small i).trans hr) ha
    _ = _ := by rw [ENNReal.tsum_mul_left]; rfl
  exact (ENNReal.div_le_iff hK0 hK).mpr (by simpa [mul_comm] using H)
theorem lam_zero {μ : Measure X} {E : Set (X × X)} {α : ℝ}
    (h : ∀ ρ > 0, ∀ δ > 0, ∃ C : Cover μ E ρ, cost C α ≤ δ) : lam μ E α = 0 := by
  apply le_antisymm _ bot_le
  apply iSup_le
  intro ρ
  by_contra! H
  obtain ⟨δ,hd,hδ⟩ := exists_between H
  obtain ⟨C,hC⟩ := h ρ.val ρ.property δ hd
  exact not_lt_of_ge ((lamR_le C α).trans hC) hδ
theorem cost_bound {ι : Type} (f : ι → ℝ≥0∞) {α : ℝ} {β M : ℝ≥0∞}
    (ha : 1 < α) (h : ∀ i, f i ≤ β) (hm : ∑' i, f i ≤ M) :
    (∑' i, (f i)^α) ≤ β^(α-1) * M := by
  calc
    _ ≤ ∑' i, β^(α-1) * f i := ENNReal.tsum_le_tsum fun i => by
      have he : (f i)^α = (f i)^(α-1) * f i := by
        calc
          _ = (f i)^((α-1)+1) := by congr 1; ring
          _ = (f i)^(α-1)*(f i)^(1:ℝ) := ENNReal.rpow_add_of_nonneg (α-1) 1 (by linarith) zero_le_one
          _ = _ := by rw [ENNReal.rpow_one]
      rw [he]
      gcongr
      exact h i
    _ = β^(α-1) * ∑' i, f i := ENNReal.tsum_mul_left
    _ ≤ _ := by gcongr
end Katona
