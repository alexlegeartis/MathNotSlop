import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic
open Matrix Finset
namespace AreaScale
lemma prodRank {ι L : Type*} [Fintype ι] [Field L] (m k : ℕ) (x : ι → Fin m → L) :
    (Matrix.of fun u v : ι => ∏ j, (x u j - x v j)^k).rank ≤ (k+1)^m := by
  classical
  let I := Fin m → Fin (k+1)
  let a := fun (u : ι) (j : Fin m) (i : Fin (k+1)) => (x u j)^i.val * (k.choose i.val : L)
  let b := fun (v : ι) (j : Fin m) (i : Fin (k+1)) => (-x v j)^(k-i.val)
  let A : Matrix ι I L := Matrix.of fun u f => ∏ j, a u j (f j)
  let B : Matrix I ι L := Matrix.of fun f v => ∏ j, b v j (f j)
  have h : (Matrix.of fun u v : ι => ∏ j, (x u j - x v j)^k) = A*B := by
    ext u v
    have e (j : Fin m) : (x u j - x v j)^k = ∑ i, a u j i * b v j i := by
      rw [sub_eq_add_neg,add_pow,← Fin.sum_univ_eq_sum_range]
      apply sum_congr rfl
      intro i _
      unfold a b
      ring
    simp only [Matrix.of_apply,e,Matrix.mul_apply,A,B]
    rw [Fintype.prod_sum (fun (j : Fin m) (i : Fin (k+1)) => a u j i*b v j i)]
    simp only [Finset.prod_mul_distrib]
    rfl
  rw [h]
  exact (Matrix.rank_mul_le_left A B).trans (A.rank_le_card_width.trans (by simp [I]))
lemma exponent_sum (p k : ℕ) (hp : p=2*k+1) (m : ℕ) :
    2*(∑ j ∈ range m, k*p^j)+1=p^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,pow_succ]
    calc
      _ = (2*(∑ j ∈ range m, k*p^j)+1)+2*k*p^m := by ring
      _ = _ := by rw [ih]; rw [hp]; ring
lemma paleyRank {ι L : Type*} [Fintype ι] [Field L] (p m k : ℕ)
    [Fact p.Prime] [CharP L p] (hp : p=2*k+1) (x : ι → L) :
    (Matrix.of fun u v : ι => (x u - x v)^((p^m-1)/2)).rank ≤ (k+1)^m := by
  have e : (p^m-1)/2 = ∑ j ∈ range m, k*p^j := by have := exponent_sum p k hp m; omega
  have he : (Matrix.of fun u v : ι => (x u - x v)^((p^m-1)/2)) =
      Matrix.of fun u v : ι => ∏ j : Fin m, ((x u)^(p^j.val) - (x v)^(p^j.val))^k := by
    ext u v
    simp only [Matrix.of_apply,e]
    rw [← Finset.prod_pow_eq_pow_sum]
    rw [← Fin.prod_univ_eq_prod_range]
    apply prod_congr rfl
    intro j _
    rw [Nat.mul_comm k,pow_mul,sub_pow_char_pow]
  rw [he]
  exact prodRank m k (fun i j => (x i)^(p^j.val))
end AreaScale
