import Nonterminating
import Mathlib.Data.Nat.Find
open Filter Set
namespace FKHyper
noncomputable section
private def digitOf (x : Bits) (i : ℕ) : Fin 2 := if x i then 1 else 0

private lemma suffix_pos {x : Bits} (hx : x ∉ eventuallyZero) (m : ℕ) :
    0 < Real.ofDigits (fun i => digitOf x (i+m)) := by
  have H : ∃ k ≥ m, x k = true := by
    by_contra h
    push_neg at h
    apply hx
    refine eventually_atTop.2 ⟨m,fun k hk => ?_⟩
    have Hk := h k hk; cases e : x k <;> simp_all
  obtain ⟨k,hk,hb⟩ := H
  let a := fun i => digitOf x (i+m)
  have he : a (k-m) = 1 := by simp [a,digitOf,Nat.sub_add_cancel hk,hb]
  have hp : 0 < Real.ofDigitsTerm a (k-m) := by
    simp [Real.ofDigitsTerm,he]
  exact hp.trans_le (Real.summable_ofDigitsTerm.le_tsum (k-m)
    (fun _ _ => Real.ofDigitsTerm_nonneg))

private lemma first_less {x y : Bits} {n : ℕ} (h : ∀ i < n, x i = y i)
    (hx : x n = false) (hy : y n = true) (hn : y ∉ eventuallyZero) :
    binaryReal x < binaryReal y := by
  have e : (∑ i ∈ Finset.range n, Real.ofDigitsTerm (digitOf x) i) =
      ∑ i ∈ Finset.range n, Real.ofDigitsTerm (digitOf y) i := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [Real.ofDigitsTerm,digitOf,h i (Finset.mem_range.mp hi)]
  have he : Real.ofDigitsTerm (digitOf x) n = 0 := by
    simp [Real.ofDigitsTerm,digitOf,hx]
  have hf : Real.ofDigitsTerm (digitOf y) n = ((2:ℝ)^(n+1))⁻¹ := by
    simp [Real.ofDigitsTerm,digitOf,hy]
  have hp : 0 < ((2:ℝ)^(n+1))⁻¹ := by positivity
  have hu := mul_le_mul_of_nonneg_left
    (Real.ofDigits_le_one (fun i => digitOf x (i+(n+1)))) hp.le
  have hv := mul_pos hp (suffix_pos hn (n+1))
  change Real.ofDigits (digitOf x) < Real.ofDigits (digitOf y)
  rw [Real.ofDigits_eq_sum_add_ofDigits (digitOf x) (n+1),
    Real.ofDigits_eq_sum_add_ofDigits (digitOf y) (n+1),
    Finset.sum_range_succ,Finset.sum_range_succ,e,he,hf]
  push_cast
  linarith

lemma binaryReal_injOn : Set.InjOn binaryReal eventuallyZeroᶜ := by
  classical
  intro x hx y hy he
  by_contra h
  have H : ∃ i, x i ≠ y i := Function.ne_iff.mp h
  let n := Nat.find H
  have hd : x n ≠ y n := Nat.find_spec H
  have hm : ∀ i < n, x i = y i := fun i hi => not_not.mp (Nat.find_min H hi)
  cases h₁ : x n <;> cases h₂ : y n
  · exact hd (h₁.trans h₂.symm)
  · exact (first_less hm h₁ h₂ hy).ne he
  · exact (first_less (fun i hi => (hm i hi).symm) h₂ h₁ hx).ne he.symm
  · exact hd (h₁.trans h₂.symm)
end
end FKHyper
