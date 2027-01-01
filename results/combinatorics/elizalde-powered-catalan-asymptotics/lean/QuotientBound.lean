import Convolution
open Filter Topology Finset
namespace CatalanConv
noncomputable section
variable {b d f : ℕ → ℝ} {e : ℝ}

lemma remainder_bound (hb : ∀ i, 0 < b i)
    (recn : ∀ n : ℕ, e*f n = b n - ∑ i ∈ Icc 1 n, d i*f (n-i))
    {C : ℝ} (n : ℕ) (H : ∀ j < n, |f j| ≤ C*b j) :
    |b n - e*f n| ≤ C*mass b d n := by
  rw [recn n,sub_sub_cancel,mass,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hi
  rw [abs_mul,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (H (n-i) (by omega)) (abs_nonneg _)

lemma quotient_limit (hb : ∀ i, 0 < b i) (he : 0 < e)
    (recn : ∀ n : ℕ, e*f n = b n - ∑ i ∈ Icc 1 n, d i*f (n-i))
    (hm : Tendsto (fun n => mass b d n / b n) atTop (𝓝 0)) :
    (∃ C : ℝ, 0 < C ∧ ∀ n, |f n| ≤ C*b n) ∧
      Tendsto (fun n => f n/b n) atTop (𝓝 (1/e)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hm.eventually_lt_const (half_pos he))
  obtain ⟨B,hB⟩ := ((Set.finite_Iic N).image (fun n => |f n|/b n)).bddAbove
  let C := max B (2/e)
  have hc : 2/e ≤ C := le_max_right _ _
  have cp : 0 < C := lt_of_lt_of_le (by positivity) hc
  have H (n : ℕ) : |f n| ≤ C*b n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n ≤ N
      · apply (div_le_iff₀ (hb n)).mp
        exact le_trans (hB ⟨n,hn,rfl⟩) (le_max_left _ _)
      have hm' := (div_lt_iff₀ (hb n)).mp (hN n (by omega))
      have ht := remainder_bound hb recn n ih
      have ha := abs_sub_le (0:ℝ) (b n) (e*f n)
      rw [zero_sub,zero_sub,abs_neg,abs_neg,abs_mul,abs_of_pos he,abs_of_pos (hb n)] at ha
      apply le_of_mul_le_mul_left _ he
      linarith [mul_le_mul_of_nonneg_left hm'.le cp.le,
        mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hc) (hb n).le]
  refine ⟨⟨C,cp,H⟩,?_⟩
  have L := hm.const_mul C
  rw [mul_zero] at L
  have T : Tendsto (fun n => (b n - e*f n)/b n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (show Tendsto (fun n => -(C*(mass b d n/b n))) atTop (𝓝 0) by simpa using L.neg) L ?_ ?_
    all_goals
      filter_upwards with n
      have hbnd : |(b n-e*f n)/b n| ≤ C*(mass b d n/b n) := by
        rw [abs_div,abs_of_pos (hb n),← mul_div_assoc]
        exact div_le_div_of_nonneg_right (remainder_bound hb recn n (fun j _ => H j)) (hb n).le
      first | exact (abs_le.mp hbnd).1 | exact (abs_le.mp hbnd).2
  have U := (T.const_sub 1).div_const e
  rw [sub_zero] at U
  refine U.congr' (Eventually.of_forall (fun n => ?_))
  change (1 - (b n-e*f n)/b n)/e = _
  field_simp [(hb n).ne',he.ne']
  <;> ring
end
end CatalanConv
