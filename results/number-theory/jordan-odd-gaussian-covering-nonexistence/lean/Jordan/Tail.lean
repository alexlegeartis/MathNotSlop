import Jordan.Distribution

namespace Jordan
open Finset
noncomputable section

def count (k : ℕ) := sm (fun j => rough (9240+j)) k

lemma periodic (n : ℕ) : rough (n+1155) = rough n := by
  have e : 4*(n+1155)+1 = (4*n+1)+4*1155 := by omega
  simp only [rough,e,Nat.gcd_add_mul_right_left]

lemma block (k : ℕ) : count (k+1155) = count k + 960 := by
  induction k with
  | zero =>
    have eq : (fun j => rough (9240+j)) = rough := by
      funext j
      rw [show 9240+j = j+1155+1155+1155+1155+1155+1155+1155+1155 by omega]
      simp only [periodic]
    unfold count
    rw [eq, zero_add, sm, zero_add]
    exact period_certificate
  | succ k ih =>
    rw [show k+1+1155 = k+1155+1 by omega]
    unfold count at ih ⊢
    rw [sm,ih,sm]
    rw [show 9240+(k+1155+1) = 9240+(k+1)+1155 by omega, periodic]
    omega

lemma count_step (k) : count (k+1) = count k + rough (9240+(k+1)) := by rw [count, sm]; rfl

lemma count_upper (k : ℕ) : 6 * count k ≤ 5*k + 5760 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : 1155 ≤ k
    · have h' := ih (k-1155) (by omega)
      have hk := block (k-1155)
      rw [Nat.sub_add_cancel h] at hk
      omega
    · have hm : Monotone count :=
        monotone_nat_of_le_succ (fun i => by rw [count_step]; omega)
      have hc := hm (show k ≤ 0+1155 by omega)
      rw [block,show count 0 = 0 from rfl] at hc
      omega

/-- The remaining budget after k sieve slots beyond the exact calculation. -/
def reserve (k : ℕ) (v : Law ℕ) := (9/4) * moment v / (40000 + 6*k)

lemma reserve_nn (k v) : 0 ≤ reserve k v :=
  div_nonneg (mul_nonneg (by norm_num) (moment_nn _)) (by positivity)

private lemma telescope (n D : ℚ) (hn : 27 ≤ n) (hD : 0 < D) (hd : D ≤ 5*n) :
    1/(12*n*n) + (9/4) * (1 + (6*n+1)/(6*n*n))/(D+6) ≤ (9/4)/D := by
  have hn' : 0 < n := by linarith
  field_simp
  nlinarith [mul_nonneg (show 0 ≤ 5*n-D by linarith) (show 0 ≤ 5*n+D by linarith),
    mul_nonneg hn'.le (show 0 ≤ 5*n-D by linarith),
    mul_nonneg hn'.le (show 0 ≤ n-27 by linarith)]

theorem charge_reserve (k i : ℕ) (hi : i < rough (9240+k+1)) (v : Law ℕ) (L : ℕ)
    (hn : 0 < 9240+k+1) :
    charge (9240+k+1) v + reserve (count k+i+1) (advance hn L v) ≤ reserve (count k+i) v := by
  let n := 9240+k+1
  let D : ℚ := 40000+6*((count k+i:ℕ):ℚ)
  have hle : 40000+6*(count k+i) ≤ 5*n := by
    have : rough (9240+k+1) ≤ 2 := by unfold rough; split <;> omega
    unfold n
    have := count_upper k
    omega
  have ht := telescope n D (by exact_mod_cast (show 27 ≤ n by unfold n; omega))
    (by unfold D; positivity) (by unfold D; exact_mod_cast hle)
  have h' : (40000:ℚ)+6*((count k+i+1:ℕ):ℚ) = D+6 := by
    unfold D; push_cast; ring
  unfold reserve
  rw [h']
  refine (add_le_add (charge_square hn v)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (advance_second hn L v)
      (by norm_num : (0:ℚ) ≤ 9/4)) (by unfold D; positivity))).trans ?_
  have aux := mul_le_mul_of_nonneg_left ht (moment_nn v)
  unfold moment at *
  unfold n D at *
  convert aux using 1 <;> ring

lemma coarse_end {v : Law ℕ} {c : ℚ} (h : Coarse v c (stage 9195)) :
    c + reserve (count 0) v < 973/1000 := by
  rw [second_certificate] at h
  have hs := h.s
  have hp := h.p
  rw [show count 0 = 0 from rfl]
  unfold reserve
  norm_num [C] at hs hp ⊢
  linarith

end
end Jordan
