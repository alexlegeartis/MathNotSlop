import Opt
namespace Trace
open Finset
lemma optPoint {V : Type*} [Fintype V] (f q z : V → ℝ) (G H : ℝ)
    (hl : ∀ v, f v ≤ H+(G-H)*q v-H*z v)
    (he : ∑ v, f v = (Fintype.card V:ℝ)*H+(G-H)*(∑ v, q v)-H*(∑ v, z v)) :
    ∀ v, f v = H+(G-H)*q v-H*z v := by
  intro v
  apply le_antisymm (hl v)
  by_contra! h
  have hh : ∑ w, f w < ∑ w, (H+(G-H)*q w-H*z w) :=
    sum_lt_sum (fun w _ => hl w) ⟨v,mem_univ _,h⟩
  rw [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,← mul_sum] at hh
  exact hh.ne he

lemma tie_extreme {A c Q Z : ℝ} (h0 : 0 ≤ Q) (hA : Q ≤ A)
    (hex : 0 < Q → Q < A → c*Q < Z) (he : Z = c*Q) : Q = 0 ∨ Q = A := by
  rcases h0.eq_or_lt with h|h
  · exact Or.inl h.symm
  rcases hA.eq_or_lt with g|g
  · exact Or.inr g
  exact ((hex h g).ne he.symm).elim
end Trace
