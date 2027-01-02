import Parameters
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
open Set MeasureTheory
namespace AV
lemma enlarged {a b : ℝ} {j : ℕ} (out : ¬ Icc a b ⊆ E j)
    (hit : (Icc a b ∩ J j).Nonempty) :
    E j ⊆ Icc (a-3*(b-a)) (b+3*(b-a)) := by
  obtain ⟨x,⟨ax,xb⟩,l,r⟩ := hit
  obtain ⟨y,⟨ay,yb⟩,hy⟩ := Set.not_subset.mp out
  change ¬(θ j-D j < y ∧ y < θ j+D j) at hy
  have sm := δ_small j
  have big : 3*D j ≤ 4*(b-a) := by
    by_contra! h
    exact hy ⟨by linarith,by linarith⟩
  rintro t ⟨lt',gt'⟩
  constructor <;> linarith
lemma sparse_total {a b : ℝ} (hab : a ≤ b) (F : Finset ℕ)
    (out : ∀ j ∈ F, ¬ Icc a b ⊆ E j)
    (hit : ∀ j ∈ F, (Icc a b ∩ J j).Nonempty) :
    (∑ j ∈ F, 2*D j) ≤ 7*(b-a) := by
  have sub : (⋃ j ∈ F, E j) ⊆ Icc (a-3*(b-a)) (b+3*(b-a)) := by
    refine iUnion_subset fun j => iUnion_subset fun hj => ?_
    exact enlarged (out j hj) (hit j hj)
  have dis : PairwiseDisjoint (↑F : Set ℕ) E :=
    fun _ _ _ _ h => disjoint_E h
  have e := measureReal_mono (μ := volume) sub (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  rw [measureReal_biUnion_finset dis (fun j _ => measurableSet_Ioo)
    (fun j _ => by unfold E; rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top),Real.volume_real_Icc_of_le (by linarith)] at e
  have len (j : ℕ) : volume.real (E j) = 2*D j := by
    unfold E
    rw [Real.volume_real_Ioo_of_le (by linarith [D_pos j])]
    ring
  simp only [len] at e
  linarith
end AV
