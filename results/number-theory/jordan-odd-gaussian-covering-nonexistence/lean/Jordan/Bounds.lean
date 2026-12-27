import Jordan.Boxes
import Jordan.Certificate

namespace Jordan
open Finset
noncomputable section

lemma up_bound {a b : ℕ} {x : ℚ} (hb : 0 < b) (h : x * b ≤ a) :
    x ≤ (up a b : ℚ) := by
  have h' : a ≤ b * up a b := by
    unfold up
    have := Nat.div_add_mod (a+b-1) b
    have := Nat.mod_lt (a+b-1) hb
    omega
  apply (mul_le_mul_iff_left₀ (show (0:ℚ) < b by exact_mod_cast hb)).mp
  rw [mul_comm (up a b : ℚ)]
  exact h.trans (by exact_mod_cast h')

lemma cast_sm (f : ℕ → ℕ) (m : ℕ) :
    (sm f m : ℚ) = ∑ i ∈ range m, (f (i+1) : ℚ) := by
  induction m with
  | zero => simp [sm]
  | succ m ih => rw [sm, Nat.cast_add, ih, sum_range_succ]

lemma Cpos : (0 : ℚ) < C := by norm_num [C]

def moment (v : Law ℕ) := v.ev fun w => (w:ℚ)^2
def prob (v : Law ℕ) (w : ℕ) := v.ev fun j => hit (j = w)
lemma moment_nn (v) : 0 ≤ moment v := v.nonneg fun _ => sq_nonneg _
lemma prob_nn (v w) : 0 ≤ prob v w := v.nonneg fun _ => hit_nn _

variable {n : ℕ} (hn : 0 < n) (L : ℕ) (v : Law ℕ)

lemma scaled_second {p : ℕ} (h : C * moment v ≤ p) :
    C * moment (advance hn L v) ≤ (↑(p + up (p*(6*n+1)) (6*n*n)) : ℚ) := by
  rw [Nat.cast_add]
  refine (mul_le_mul_of_nonneg_left (advance_second hn L v) Cpos.le).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right h
    (add_nonneg zero_le_one (div_nonneg (by positivity) (by positivity)))).trans ?_
  rw [mul_add, mul_one]
  apply add_le_add le_rfl
  apply up_bound (by positivity)
  push_cast
  field_simp
  exact le_rfl

lemma scaled_first {m : ℕ} (h : C * v.ev (fun w => (w:ℚ)) ≤ m) :
    C * (advance hn L v).ev (fun w => (w:ℚ)) ≤ (↑(m + up m (3*n)) : ℚ) := by
  rw [Nat.cast_add]
  refine (mul_le_mul_of_nonneg_left (advance_first hn L v) Cpos.le).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right h
    (add_nonneg zero_le_one (div_nonneg (by positivity) (by positivity)))).trans ?_
  rw [mul_add, mul_one]
  apply add_le_add le_rfl
  apply up_bound (by positivity)
  push_cast
  field_simp
  exact le_rfl

lemma loss_square (x : ℚ) : loss (1/4) x ≤ x^2 :=
  max_le (by linarith [sq_nonneg (x-1/2)]) (sq_nonneg _)

lemma charge_square (hn : 0 < n) (v : Law ℕ) :
    charge n v ≤ moment v / (12*n*n) := by
  unfold charge moment
  refine (mul_le_mul_of_nonneg_left (v.mono fun w =>
    loss_square ((w:ℚ)*(1/(4*n)))) (by norm_num : (0:ℚ) ≤ 4/3)).trans ?_
  simp only [mul_pow, v.mul]
  apply le_of_eq
  field_simp
  ring

include hn in
lemma scaled_charge {p : ℕ} (h : C * moment v ≤ p) :
    C * charge n v ≤ (up p (12*n*n) : ℚ) := by
  apply up_bound (by positivity)
  push_cast
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (charge_square hn v) Cpos.le) (by positivity)).trans ?_
  rw [mul_assoc,div_mul_cancel₀ _ (by positivity)]
  exact h

lemma charge_eq (hn : 0 < n) (v : Law ℕ) :
    charge n v * (3*n) =
      v.ev (fun w => (w:ℚ)) + (∑ i ∈ range n, ((n-i:ℕ):ℚ) * prob v i) - n := by
  have aux (w : ℕ) : (4/3) * loss (1/4) ((w:ℚ) * (1/(4*n))) * (3*n) =
      (w:ℚ) + (∑ i ∈ range n, ((n-i:ℕ):ℚ) * hit (w=i)) - n := by
    have hs : (∑ i ∈ range n, ((n-i:ℕ):ℚ) * hit (w=i)) = ((n-w:ℕ):ℚ) := by
      by_cases h : w < n
      · rw [sum_eq_single_of_mem w (mem_range.mpr h)]
        · simp
        intro i _ hi
        simp [Ne.symm hi]
      · rw [Nat.sub_eq_zero_of_le (le_of_not_gt h),Nat.cast_zero]
        apply sum_eq_zero
        intro i hi
        have : w ≠ i := by have := mem_range.mp hi; omega
        simp [this]
    rw [hs]
    have hn' : (0:ℚ) < n := by exact_mod_cast hn
    rcases le_total w n with h|h
    · have h' : (w:ℚ) ≤ n := by exact_mod_cast h
      have h0 : (w:ℚ) * (1/(4*n)) - 1/4 ≤ 0 := by field_simp; linarith
      rw [loss, max_eq_right h0, Nat.cast_sub h]
      ring
    · have h' : (n:ℚ) ≤ w := by exact_mod_cast h
      have h0 : 0 ≤ (w:ℚ) * (1/(4*n)) - 1/4 := by field_simp; linarith
      rw [loss, max_eq_left h0,Nat.sub_eq_zero_of_le h,Nat.cast_zero]
      field_simp
      ring
  have h := congrArg v.ev (funext aux)
  simp only [v.mul, v.scale, v.sub, v.add, v.const, v.sum] at h
  exact h

lemma scaled_exact {m : ℕ} {d : ℕ → ℕ} (hn : 0 < n) (hu : n ≤ 45)
    (hm : C * v.ev (fun w => (w:ℚ)) ≤ m) (h0 : prob v 0 = 0)
    (hd : ∀ w, 0 < w → w < 45 → C * prob v w ≤ d w) :
    C * charge n v ≤ (up (m + sm (fun w => (n-w)*d w) (n-1) - n*C) (3*n) : ℚ) := by
  apply up_bound (by positivity)
  let f := fun w => (n-w)*d w
  have hcut : C * (∑ i ∈ range n, ((n-i:ℕ):ℚ) * prob v i) ≤ (sm f (n-1):ℚ) := by
    conv_lhs => arg 2; arg 1; rw [← Nat.sub_add_cancel hn]
    rw [sum_range_succ',h0, mul_zero,add_zero,mul_sum,cast_sm]
    apply sum_le_sum
    intro i hi
    have := mem_range.mp hi
    unfold f
    rw [Nat.cast_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hd _ (by omega) (by omega)) (Nat.cast_nonneg _)
  have hsub : (m:ℚ) + (sm f (n-1):ℚ) - (n:ℚ)*C ≤ ↑(m + sm f (n-1) - n*C) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show m + sm f (n-1) ≤ (m + sm f (n-1) - n*C) + n*C by omega)
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_assoc, charge_eq hn]
  linarith only [hcut,hm,hsub]

end
end Jordan
