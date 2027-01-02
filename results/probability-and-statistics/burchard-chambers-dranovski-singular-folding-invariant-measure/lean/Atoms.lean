import Cocycle
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Algebra.InfiniteSum.Basic
open Function MeasureTheory Filter
namespace FoldDK
lemma no_atom {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ : Measure X) [IsFiniteMeasure μ] (T : X → X) (s : X → ℤ) (c : ℝ)
    (hc : 0 < c) (law : ∀ x, μ.real {T x} = c ^ (s x) * μ.real {x})
    (x : X) (inj : Injective (fun n : ℕ => T^[n] x))
    (dk : ∀ N : ℕ, ∃ q > N, |∑ j ∈ Finset.range q, s (T^[j] x)| ≤ 4) :
    μ.real {x} = 0 := by
  have series : Summable (fun n : ℕ => μ.real {T^[n] x}) :=
    summable_measure_toReal (μ := μ) (f := fun n => {T^[n] x})
      (fun _ => measurableSet_singleton _) (fun _ _ h => Set.disjoint_singleton.mpr (inj.ne h))
  by_contra hn
  have pos : 0 < μ.real {x} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hn)
  obtain ⟨ε,he,lower⟩ := bounded_mass c hc
  obtain ⟨N,hN⟩ := eventually_atTop.1 (series.tendsto_atTop_zero.eventually
    (Iio_mem_nhds (mul_pos he pos)))
  obtain ⟨q,hq,b⟩ := dk N
  have hh : μ.real {T^[q] x} < ε * μ.real {x} := hN q hq.le
  have eq := orbit_mass T (fun y => μ.real {y}) s c hc law x q
  rw [eq] at hh
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_right (lower _ b) pos.le)) hh
end FoldDK
