import CountKernel
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
open MeasureTheory
open scoped ENNReal
namespace CompactChain
variable {S : Type} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]

theorem atoms_positive [TopologicalSpace S] {A : Type} (e : A → S) (he : DenseRange e)
    (w : S → ℝ≥0∞) (hp : ∀ a, 0 < w (e a))
    (U : Set S) (ho : IsOpen U) (hne : U.Nonempty) : 0 < atoms w U := by
  obtain ⟨a,ha⟩ := he.exists_mem_open ho hne
  have H := measure_mono (μ := atoms w) (Set.singleton_subset_iff.mpr ha)
  rw [atom] at H
  exact (hp a).trans_le H

lemma real_mass {f : S → ℝ} (hf : HasSum f 1) (hp : ∀ s, 0 ≤ f s) :
    HasSum (fun s => ENNReal.ofReal (f s)) 1 := by
  have e := ENNReal.ofReal_tsum_of_nonneg hp hf.summable
  rw [hf.tsum_eq,ENNReal.ofReal_one] at e
  rw [e]
  exact ENNReal.summable.hasSum

lemma real_pair {w : S → ℝ} {p : S → S → ℝ}
    (hw : ∀ s, 0 ≤ w s) (hp : ∀ s t, 0 ≤ p s t) (s t : S)
    (h : HasSum (fun z => w z * p s z * p z t) 1) :
    HasSum (fun z => ENNReal.ofReal (w z) * ENNReal.ofReal (p s z) *
      ENNReal.ofReal (p z t)) 1 := by
  have H := real_mass h (fun z => mul_nonneg (mul_nonneg (hw z) (hp s z)) (hp z t))
  refine H.congr_fun ?_
  intro z
  rw [ENNReal.ofReal_mul (mul_nonneg (hw z) (hp s z)), ENNReal.ofReal_mul (hw z)]
end CompactChain
