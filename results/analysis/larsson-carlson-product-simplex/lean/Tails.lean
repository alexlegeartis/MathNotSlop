import Basic
open Real
namespace CarlsonTails
noncomputable section
def decay (d : ℝ) (m : ℤ) := exp (-d * |(m:ℝ)|)
lemma decay_sum {d : ℝ} (hd : 0 < d) : Summable (decay d) := by
  have h := summable_geometric_of_lt_one (exp_pos (-d)).le (exp_lt_one_iff.mpr (neg_lt_zero.mpr hd))
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa [decay, abs_of_nonneg, ← Real.exp_nat_mul, mul_comm] using h

theorem dyadic {θ p : ℝ} (ht : 0 < θ) (hu : θ < 1) (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ A B : ℝ, 0 < A → 0 < B →
      ∀ f : ℤ → ℝ, (∀ m, 0 ≤ f m) →
      (∀ m, f m ≤ (2:ℝ)^(-(1-θ)*(m:ℝ))*A) →
      (∀ m, f m ≤ (2:ℝ)^(θ*((m:ℝ)+1))*B) →
      Summable (fun m => f m ^ p) ∧
      (∑' m, f m ^ p) ≤ C * (A^(p*θ)*B^(p*(1-θ))) := by
  let L := log 2
  have hl : 0 < L := log_pos (by norm_num)
  let d := p * L * min θ (1-θ)
  have hd : 0 < d := mul_pos (mul_pos hp hl) (lt_min ht (sub_pos.mpr hu))
  have hs := decay_sum hd
  refine ⟨exp (p*L) * ∑' m, decay d m, mul_pos (exp_pos _) (hs.tsum_pos (fun _ => (exp_pos _).le) 0 (exp_pos _)), ?_⟩
  intro A B ha hb f hf hA hB
  let j : ℤ := ⌊(log A - log B)/L⌋
  have hj : (j:ℝ)*L ≤ log A-log B := (le_div_iff₀ hl).mp (Int.floor_le _)
  have hj' : log A-log B < ((j:ℝ)+1)*L := (div_lt_iff₀ hl).mp (Int.lt_floor_add_one _)
  let W := A^(p*θ)*B^(p*(1-θ))
  have hw : 0 < W := by unfold W; positivity
  have bnd (m : ℤ) : f m ^ p ≤ exp (p*L)*W * decay d (m-j) := by
    have e : exp (p*L)*W * decay d (m-j) =
        exp (p*L + (log A*(p*θ)+log B*(p*(1-θ))) + -d * |(m:ℝ)-j|) := by
      unfold W decay
      rw [Int.cast_sub, Real.rpow_def_of_pos ha, Real.rpow_def_of_pos hb, ← exp_add, ← exp_add, ← exp_add]
    rw [e]
    have aux (a : ℝ) (h : f m ≤ exp a) : f m ^ p ≤ exp (a*p) := by
      simpa [Real.rpow_def_of_pos (exp_pos a)] using Real.rpow_le_rpow (hf m) h hp.le
    by_cases h : (j:ℝ) ≤ m
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      apply le_trans (aux (L * (-(1-θ)*(m:ℝ)) + log A) (by
        rw [exp_add,exp_log ha]; simpa [L,Real.rpow_def_of_pos (show (0:ℝ)<2 by norm_num)] using hA m))
      apply exp_le_exp.mpr
      have h1 := mul_le_mul_of_nonneg_left (min_le_right θ (1-θ)) (mul_pos hp hl).le
      change d ≤ _ at h1
      linarith only [mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr h),
        mul_pos (sub_pos.mpr hj') (mul_pos hp (sub_pos.mpr hu)), mul_pos (mul_pos hp hl) ht]
    · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]
      apply le_trans (aux (L * (θ*((m:ℝ)+1)) + log B) (by
        rw [exp_add,exp_log hb]; simpa [L,Real.rpow_def_of_pos (show (0:ℝ)<2 by norm_num)] using hB m))
      apply exp_le_exp.mpr
      have h1 := mul_le_mul_of_nonneg_left (min_le_left θ (1-θ)) (mul_pos hp hl).le
      change d ≤ _ at h1
      linarith only [mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr ((lt_of_not_ge h).le)),
        mul_nonneg (sub_nonneg.mpr hj) (mul_pos hp ht).le, mul_pos (mul_pos hp hl) (sub_pos.mpr hu)]
  let e := Equiv.subRight j
  have hg : Summable (fun m => exp (p*L)*W * decay d (m-j)) :=
    (e.summable_iff.mpr hs).mul_left _
  have sf := Summable.of_nonneg_of_le (fun m => Real.rpow_nonneg (hf m) _) bnd hg
  refine ⟨sf, (sf.tsum_le_tsum bnd hg).trans_eq ?_⟩
  rw [tsum_mul_left, show (∑' m, decay d (m-j)) = ∑' m, decay d m from e.tsum_eq (decay d)]
  unfold W
  ring
end
end CarlsonTails
