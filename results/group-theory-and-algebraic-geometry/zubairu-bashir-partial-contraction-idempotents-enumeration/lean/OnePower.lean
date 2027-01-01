import TailCount
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
namespace ZB
lemma onePower {ι R : Type*} [Fintype ι] [Subsingleton ι] [CommSemiring R]
    (z : ι → ℕ) (i : ι) (m : ℕ) (v : R) :
    tailPoly z i m v = (1+v)^m := by
  letI : Unique ι := ⟨⟨i⟩, fun j => Subsingleton.elim j i⟩
  have recT (k : ℕ) : tailPoly z i k v =
      1 + v * ∑ a : Fin k, tailPoly z i (k-(a.val+1)) v := by
    rw [tail_recurrence]
    simp only [Fintype.sum_unique,show (default : ι) = i from rfl,
      Nat.dist_self,Nat.zero_le,if_true]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,← ih]
    have step : tailPoly z i (m+1) v = 1 + v * (tailPoly z i m v +
        ∑ a : Fin m, tailPoly z i (m-(a.val+1)) v) := by
      rw [recT (m+1), Fin.sum_univ_succ]
      simp only [Fin.val_zero,zero_add,Nat.add_sub_cancel,Fin.val_succ,
        Nat.succ_sub_succ_eq_sub,Nat.sub_zero]
    rw [step,mul_add,add_comm (v * tailPoly z i m v),← add_assoc,← recT m]
    ring
end ZB
