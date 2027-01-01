import RChoose
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic
namespace Trace
open Finset
lemma rchoose_nat {n r : ℕ} (h : r ≤ n) : rchoose n r = (n.choose r:ℝ) := by
  have he : (∏ i ∈ range r, ((n:ℝ)-i)) = (n.descFactorial r:ℝ) := by
    rw [Nat.descFactorial_eq_prod_range,Nat.cast_prod]
    exact prod_congr rfl fun i hi => (Nat.cast_sub ((mem_range.mp hi).le.trans h)).symm
  unfold rchoose
  rw [he,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  field_simp
lemma rchoose_pos {x : ℝ} {r : ℕ} (hx : (r:ℝ) ≤ x) : 0 < rchoose x r := by
  refine div_pos (prod_pos fun i hi => sub_pos.mpr ?_) (by positivity)
  exact lt_of_lt_of_le (by exact_mod_cast mem_range.mp hi) hx
lemma rchoose_step (x : ℝ) (r : ℕ) :
    rchoose x (r+1) = rchoose x r * (x-r)/(r+1:ℝ) := by
  unfold rchoose
  rw [prod_range_succ,Nat.factorial_succ]
  push_cast
  field_simp <;> ring
lemma ratio_strict {x y : ℝ} {e r : ℕ} (he : e < r) (hx : (r:ℝ) ≤ x) (hxy : x < y) :
    rchoose y e * rchoose x r < rchoose x e * rchoose y r := by
  induction r with
  | zero => omega
  | succ r ih =>
    have hxr : (r:ℝ) < x := lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self r) hx
    have he' : (e:ℝ) ≤ x := le_trans (by exact_mod_cast he.le) hx
    have hle : rchoose y e * rchoose x r ≤ rchoose x e * rchoose y r := by
      rcases (Nat.le_of_lt_succ he).eq_or_lt with h|h
      · subst r; exact le_of_eq (mul_comm _ _)
      · exact (ih h hxr.le).le
    rw [rchoose_step x r,rchoose_step y r,← mul_div_assoc,← mul_div_assoc,
        ← mul_assoc,← mul_assoc,div_lt_div_iff_of_pos_right (by positivity)]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hxr.le))
      (mul_lt_mul_of_pos_left (sub_lt_sub_right hxy _) (mul_pos (rchoose_pos he') (rchoose_pos (hxr.trans hxy).le)))
lemma rchoose_exists {n r : ℕ} (hn : r ≤ n) {t : ℝ} (ht : 1 ≤ t) (hu : t ≤ n.choose r) :
    ∃ x ∈ Set.Icc (r:ℝ) n, rchoose x r = t := by
  have hc : Continuous (fun x => rchoose x r) := by unfold rchoose; fun_prop
  apply intermediate_value_Icc (show (r:ℝ) ≤ n by exact_mod_cast hn) hc.continuousOn
  simp only [Set.mem_Icc,rchoose_nat hn,rchoose_nat (le_refl r),Nat.choose_self,Nat.cast_one]
  exact ⟨ht,hu⟩
end Trace
