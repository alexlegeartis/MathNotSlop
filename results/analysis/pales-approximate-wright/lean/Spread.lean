import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
open Set
namespace Pales
lemma spread (D : ℝ →+ ℝ) (a b : ℝ) (hab : a < b)
    (h : ∃ M : ℝ, ∀ x ∈ Icc a b, |D x| ≤ M)
    (c d : ℝ) : ∃ M : ℝ, ∀ x ∈ Icc c d, |D x| ≤ M := by
  obtain ⟨M,hM⟩ := h
  obtain ⟨n,hn⟩ := exists_nat_gt ((d-c)/(b-a))
  have hn' := (div_lt_iff₀ (sub_pos.mpr hab)).mp hn
  let N : ℝ := (n:ℝ)+1
  have hN : 0 < N := by unfold N; linarith [Nat.cast_nonneg (α:=ℝ) n]
  refine ⟨|D c| + N * (2*M),?_⟩
  intro x hx
  let t := (x-c)/N
  have ht : t*N = x-c := div_mul_cancel₀ _ hN.ne'
  have h0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) hN.le
  have h1 : t ≤ b-a := by
    apply (div_le_iff₀ hN).mpr
    unfold N
    nlinarith [hx.2]
  have hm : |D t| ≤ 2*M := by
    have hh := abs_add_le (D (a+t)) (-D a)
    rw [abs_neg,← sub_eq_add_neg] at hh
    have he : D (a+t) - D a = D t := by rw [map_add,add_sub_cancel_left]
    rw [he] at hh
    linarith [hM a ⟨le_rfl,hab.le⟩,hM (a+t) ⟨by linarith,by linarith⟩]
  have he : x = c + ((n+1) : ℕ) • t := by
    rw [nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    unfold N at ht
    nlinarith
  calc
    |D x| = |D c + N * D t| := by
      rw [he,map_add,map_nsmul,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    _ ≤ |D c| + |N * D t| := abs_add_le _ _
    _ ≤ _ := by rw [abs_mul,abs_of_pos hN]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hm hN.le)
end Pales
