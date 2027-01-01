import Base
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
open Finset
namespace Baratchart
noncomputable section
open scoped Classical
variable {n N : ℕ}

def bins (a : Fin N → ℝ) (y : Fin N → E n) (z : E n) :=
  ∑ i, if y i = z then a i else 0
lemma bins_mem (a : Fin N → ℝ) (y : Fin N → E n) (z : E n)
    (hz : bins a y z ≠ 0) : z ∈ univ.image y := by
  by_contra e
  apply hz
  apply sum_eq_zero
  intro i _
  exact if_neg fun h => e (mem_image.mpr ⟨i,mem_univ _,h⟩)
def weights (a : Fin N → ℝ) (y : Fin N → E n) : E n →₀ ℝ :=
  Finsupp.onFinset (univ.image y) (bins a y) (bins_mem a y)
lemma weights_sub (a : Fin N → ℝ) (y : Fin N → E n) :
    (weights a y).support ⊆ univ.image y :=
  fun z hz => bins_mem a y z (Finsupp.mem_support_iff.mp hz)
lemma weights_sum (a : Fin N → ℝ) (y : Fin N → E n) (f : E n → ℝ) :
    ∑ z ∈ (weights a y).support, weights a y z * f z = ∑ i, a i * f (y i) := by
  classical
  calc
    _ = ∑ z ∈ univ.image y, weights a y z * f z := by
      apply sum_subset (weights_sub a y)
      intro z _ h
      rw [Finsupp.notMem_support_iff.mp h,zero_mul]
    _ = _ := by
      change ∑ z ∈ univ.image y, (∑ i, if y i = z then a i else 0) * f z = _
      simp_rw [sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      have h : y i ∈ univ.image y := mem_image.mpr ⟨i,mem_univ _,rfl⟩
      simp [ite_mul, h, eq_comm]

def paramAtom (a : Fin N → ℝ) (y : Fin N → E n) (ha : ∀ i, 0 ≤ a i)
    (hs : ∑ i, a i = 1) (hy : ∀ i, ‖y i‖ < 1) : Atom n where
  w := weights a y
  nonneg := by
    intro z
    change 0 ≤ ∑ i, if y i = z then a i else 0
    exact sum_nonneg fun i _ => by split <;> simp [ha i]
  total := by simpa [hs] using weights_sum a y (fun _ => 1)
  inside := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp (weights_sub a y hz)
    exact hy i

lemma param_card (a : Fin N → ℝ) (y : Fin N → E n) (ha hs hy) :
    (paramAtom a y ha hs hy).w.support.card ≤ N := by
  exact (card_le_card (weights_sub a y)).trans (card_image_le.trans (by simp))
lemma param_pot (a : Fin N → ℝ) (y : Fin N → E n) (ha hs hy) (x : E n) :
    potA (paramAtom a y ha hs hy) x = ∑ i, a i * ker n (x-y i) :=
  weights_sum a y (fun z => ker n (x-z))

lemma pad (A : Atom n) (hN : A.w.support.card ≤ N) :
    ∃ (a : Fin N → ℝ) (y : Fin N → E n), (∀ i, 0 ≤ a i) ∧ (∑ i, a i = 1) ∧
      (∀ i, ‖y i‖ < 1) ∧ ∀ f : E n → ℝ,
      (∑ i, a i * f (y i)) = ∑ z ∈ A.w.support, A.w z * f z := by
  classical
  let S := A.w.support
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥S ≤ Fintype.card (Fin N) by simpa [S] using hN)
  let a := Function.extend e (fun z : ↥S => A.w z.val) (fun _ => (0:ℝ))
  let y := Function.extend e (fun z : ↥S => z.val) (fun _ => (0:E n))
  have eq (f : E n → ℝ) : (∑ i, a i * f (y i)) = ∑ z ∈ S, A.w z * f z := by
    rw [← Finset.sum_coe_sort S (fun z => A.w z * f z)]
    symm
    apply Fintype.sum_of_injective e e.injective
    · intro i hi
      have h : ¬∃ z, e z = i := hi
      simp [a, Function.extend, h]
    · intro z
      simp [a,y,e.injective.extend_apply]
  refine ⟨a,y,?_,?_,?_,eq⟩
  · intro i
    by_cases h : ∃ z, e z = i
    · obtain ⟨z,rfl⟩ := h
      simpa only [a,e.injective.extend_apply] using A.nonneg z.val
    · simp [a,Function.extend,h]
  · have hh := eq (fun _ => 1)
    simp only [mul_one] at hh
    exact hh.trans A.total
  · intro i
    by_cases h : ∃ z, e z = i
    · obtain ⟨z,rfl⟩ := h
      simpa only [y,e.injective.extend_apply] using A.inside z.val z.property
    · simp [y,Function.extend,h]
end
end Baratchart
