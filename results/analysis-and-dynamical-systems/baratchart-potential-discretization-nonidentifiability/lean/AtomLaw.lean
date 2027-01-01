import Base
import Mathlib.Data.ENNReal.BigOperators
open MeasureTheory Set
open scoped ENNReal Topology
namespace Baratchart
noncomputable section
open scoped Classical
variable {n : ℕ}

lemma pot_atom (a : Atom n) (x : E n) : pot n (atomMeasure a) x = potA a x := by
  unfold pot atomMeasure potA
  rw [integral_finsetSum_measure]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (a.nonneg i),smul_eq_mul]
  · intro i _
    exact (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top

lemma prob_atom (a : Atom n) : prob (atomMeasure a) := by
  unfold prob atomMeasure
  rw [Measure.finsetSum_apply]
  simp only [Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => a.nonneg i),a.total,ENNReal.ofReal_one]

lemma prob_count (a : Atom n) : prob (countMeasure a) := by
  unfold prob countMeasure
  rw [Measure.smul_apply,Measure.finsetSum_apply]
  have h : (atomCount a : ℝ≥0∞) ≠ 0 := by exact_mod_cast (atomCount_pos a).ne'
  simp only [Measure.dirac_apply_of_mem (Set.mem_univ _),Finset.sum_const,nsmul_eq_mul,
    mul_one,smul_eq_mul]
  exact ENNReal.inv_mul_cancel h (by finiteness)

lemma carried_atom (a : Atom n) {C : Set (E n)} (h : ∀ i ∈ a.w.support, i ∈ C) :
    carried (atomMeasure a) C := by
  unfold carried atomMeasure
  rw [Measure.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro i hi
  simp [Measure.smul_apply,Measure.dirac_apply,Set.indicator, h i hi]

lemma atom_singleton (a : Atom n) (x : E n) :
    atomMeasure a {x} = ENNReal.ofReal (a.w x) := by
  unfold atomMeasure
  rw [Measure.finsetSum_apply,Finset.sum_eq_single x]
  · simp [Measure.smul_apply]
  · intro y _ h
    simp [Measure.smul_apply,Measure.dirac_apply,Set.indicator,h]
  · intro h
    simp [Finsupp.notMem_support_iff.mp h]

lemma atomMeasure_injective : Function.Injective (atomMeasure (n:=n)) := by
  intro a b hab
  have he : a.w = b.w := by
    ext x
    have H := congrArg (fun m : Measure (E n) => m {x}) hab
    change atomMeasure a {x} = atomMeasure b {x} at H
    rw [atom_singleton,atom_singleton] at H
    simpa [ENNReal.toReal_ofReal (a.nonneg x),ENNReal.toReal_ofReal (b.nonneg x)] using
      congrArg ENNReal.toReal H
  cases a; cases b; cases he; rfl

lemma support_atom (a : Atom n) : (atomMeasure a).support = (a.w.support : Set (E n)) := by
  apply Set.Subset.antisymm
  · apply Measure.support_subset_of_isClosed a.w.support.finite_toSet.isClosed
    rw [mem_ae_iff]
    exact (show atomMeasure a ((a.w.support : Set (E n))ᶜ) = 0 from
      carried_atom a (fun i hi => hi))
  · intro x hx
    apply (Measure.mem_support_iff_forall _).mpr
    intro U hU
    have hp : 0 < a.w x := lt_of_le_of_ne (a.nonneg x) (Ne.symm (Finsupp.mem_support_iff.mp hx))
    have h : 0 < atomMeasure a {x} := by rw [atom_singleton]; exact ENNReal.ofReal_pos.mpr hp
    exact h.trans_le (measure_mono (singleton_subset_iff.mpr (mem_of_mem_nhds hU)))
end
end Baratchart
