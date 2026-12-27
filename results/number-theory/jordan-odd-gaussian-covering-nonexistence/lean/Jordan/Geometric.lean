import Jordan.Law

namespace Jordan
open Finset
noncomputable section

def Q (n : ℕ) : ℚ := 4 * n + 1
lemma Qpos (n) : 0 < Q n := by unfold Q; positivity
lemma Qbig {n} (hn : 0 < n) : 5 ≤ Q n := by
  have : (1:ℚ) ≤ n := by exact_mod_cast hn
  unfold Q; linarith

def tail (n : ℕ) : ℕ → ℚ
  | 0 => 1
  | a+1 => 4 / (3 * Q n ^ (a+1))

def mass (n L a : ℕ) : ℚ :=
  if a = L then tail n a else tail n a - tail n (a+1)

lemma tail_nn (n a) : 0 ≤ tail n a := by
  have := Qpos n
  cases a with
  | zero => exact zero_le_one
  | succ a => exact div_nonneg (by norm_num) (mul_nonneg (by norm_num) (pow_nonneg this.le _))

lemma tail_next (n a) : tail n (a+2) * Q n = tail n (a+1) := by
  have := Qpos n
  simp only [tail, pow_succ]
  field_simp

lemma mass_nn {n} (hn : 0 < n) (L a) : 0 ≤ mass n L a := by
  unfold mass
  split
  · exact tail_nn _ _
  apply sub_nonneg.mpr
  have hq := Qbig hn
  cases a with
  | zero =>
    simp only [tail, zero_add, pow_one]
    apply (div_le_iff₀ (by linarith : 0 < 3*Q n)).mpr
    linarith
  | succ a =>
    have := mul_le_mul_of_nonneg_left (show 1 ≤ Q n by linarith) (tail_nn n (a+2))
    rw [mul_one, tail_next] at this
    exact this

lemma parts (n L) (f : ℕ → ℚ) :
    (∑ a ∈ range (L+1), mass n L a * f a) =
      f 0 + ∑ i ∈ range L, tail n (i+1) * (f (i+1) - f i) := by
  rw [sum_range_succ]
  rw [sum_congr (s₂ := range L) (g := fun a => (tail n a - tail n (a+1)) * f a)
    rfl (fun i hi => by rw [mass, if_neg (mem_range.mp hi).ne])]
  rw [mass, if_pos rfl]
  have hs := sum_range_sub (fun i => tail n i * f i) L
  rw [show tail n 0 = 1 from rfl, one_mul] at hs
  simp only [sub_mul, mul_sub, sum_sub_distrib] at hs ⊢
  linarith

def geom {n} (hn : 0 < n) (L : ℕ) : Law ℕ :=
  Law.weighted (range (L+1)) (mass n L) (fun i _ => mass_nn hn L i)
    (by simpa using parts n L (fun _ => 1))

variable {n : ℕ} (hn : 0 < n) (L : ℕ)
lemma geom_ev (f : ℕ → ℚ) :
    (geom hn L).ev f = f 0 + ∑ i ∈ range L, tail n (i+1) * (f (i+1) - f i) := parts _ _ _

lemma geom_tail {e : ℕ} (he : e ≤ L) :
    (geom hn L).ev (fun k => hit (e ≤ k)) = tail n e := by
  cases e with
  | zero => simp [tail]
  | succ e =>
    rw [geom_ev, sum_eq_single_of_mem e (mem_range.mpr he)]
    · simp [tail]
    intro i _ hi
    rcases lt_or_gt_of_ne hi with h|h
    · simp [show ¬ e+1 ≤ i+1 by omega, show ¬ e+1 ≤ i by omega]
    · simp [show e+1 ≤ i+1 by omega, show e+1 ≤ i by omega]

lemma geometric_sum (n L : ℕ) :
    (4 * n : ℚ) * (∑ i ∈ range L, tail n (i+1)) = 4/3 - tail n (L+1) * Q n := by
  induction L with
  | zero =>
    have := Qpos n
    simp only [range_zero, sum_empty, mul_zero, tail, zero_add, pow_one]
    field_simp
    ring
  | succ L ih =>
    rw [sum_range_succ, mul_add, ih, tail_next]
    unfold Q
    ring

lemma first_bound : (geom hn L).ev (fun k => (k:ℚ)+1) ≤ 1 + 1/(3*(n:ℚ)) := by
  rw [geom_ev]
  simp only [Nat.cast_zero, zero_add, Nat.cast_add, Nat.cast_one, add_sub_cancel_left, mul_one]
  apply add_le_add le_rfl
  have hp : (0:ℚ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ (by positivity)]
  linarith [geometric_sum n L, mul_nonneg (tail_nn n (L+1)) (Qpos n).le]

lemma geometric_weighted (n L : ℕ) :
    (4*n:ℚ) * (∑ i ∈ range L, tail n (i+1) * (i:ℚ)) =
      (∑ i ∈ range L, tail n (i+1)) - tail n (L+1) * Q n * L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ, sum_range_succ, mul_add, ih, tail_next]
    push_cast
    unfold Q
    ring

lemma second_bound : (geom hn L).ev (fun k => ((k:ℚ)+1)^2) ≤
    1 + (6*(n:ℚ)+1)/(6*n*n) := by
  rw [geom_ev]
  have e (i : ℕ) : tail n (i+1) * (((↑(i+1):ℚ)+1)^2 - ((i:ℚ)+1)^2) =
      2 * (tail n (i+1) * (i:ℚ)) + 3 * tail n (i+1) := by push_cast; ring
  simp only [e, sum_add_distrib, ← mul_sum, Nat.cast_zero, zero_add, one_pow]
  apply add_le_add le_rfl
  have hp : (0:ℚ) < n := by exact_mod_cast hn
  have ht := mul_nonneg (tail_nn n (L+1)) (Qpos n).le
  have h := geometric_sum n L
  have h' := geometric_weighted n L
  rw [le_div_iff₀ (by positivity)]
  linarith [congrArg (fun z : ℚ => z * n) h, congrArg (fun z : ℚ => z * n) h',
    mul_nonneg ht hp.le, mul_nonneg (mul_nonneg ht (Nat.cast_nonneg L)) hp.le]

/-- Independent multiplication of the load by one plus the truncated geometric variable. -/
def advance (v : Law ℕ) := (geom hn L).bind fun k => v.map fun w => w * (k+1)

lemma advance_ev (v : Law ℕ) (f : ℕ → ℚ) :
    (advance hn L v).ev f = (geom hn L).ev (fun k => v.ev (fun w => f (w * (k+1)))) := rfl

lemma advance_first (v : Law ℕ) :
    (advance hn L v).ev (fun w => (w:ℚ)) ≤ v.ev (fun w => (w:ℚ)) * (1+1/(3*n)) := by
  rw [advance_ev]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, v.mul, Law.scale]
  exact mul_le_mul_of_nonneg_left (first_bound hn L) (v.nonneg fun _ => by positivity)

lemma advance_second (v : Law ℕ) :
    (advance hn L v).ev (fun w => (w:ℚ)^2) ≤
      v.ev (fun w => (w:ℚ)^2) * (1 + (6*(n:ℚ)+1)/(6*n*n)) := by
  rw [advance_ev]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow, v.mul, Law.scale]
  exact mul_le_mul_of_nonneg_left (second_bound hn L) (v.nonneg fun _ => sq_nonneg _)

end
end Jordan
