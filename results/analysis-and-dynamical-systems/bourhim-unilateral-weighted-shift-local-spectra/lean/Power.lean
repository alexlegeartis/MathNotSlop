import Base
open Set Filter Finset
open scoped ENNReal NNReal Topology
namespace Bourhim
noncomputable section
namespace Weights
variable (W : Weights)

lemma pow_coord_zero (x : H) (n k : ℕ) (hk : k<n) : (W.S^n : H →L[ℂ] H) x k=0 := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    rw [pow_succ',ContinuousLinearMap.mul_apply]
    cases k with
    | zero => exact W.S_zero _
    | succ k => rw [W.S_succ,ih k (by omega),mul_zero]

lemma pow_coord (x : H) (n k : ℕ) :
    (W.S^n : H →L[ℂ] H) x (k+n) = ((W.beta (k+n)/W.beta k : ℝ):ℂ)*x k := by
  induction n with
  | zero =>
    simp [ContinuousLinearMap.one_apply, (W.beta_pos k).ne']
  | succ n ih =>
    rw [pow_succ',ContinuousLinearMap.mul_apply,show k+(n+1)=k+n+1 by omega,W.S_succ,ih,W.beta_succ]
    push_cast
    ring

lemma ratio_le_norm (n k : ℕ) : W.beta (k+n)/W.beta k≤‖W.S^n‖ := by
  have E := W.pow_coord (e k) n k
  rw [e_self,mul_one] at E
  have hcoord := coord_le ((W.S^n : H →L[ℂ] H) (e k)) (k+n)
  rw [E,Complex.norm_real,Real.norm_of_nonneg (div_nonneg (W.beta_pos _).le (W.beta_pos _).le)] at hcoord
  exact hcoord.trans (by simpa only [e_norm,mul_one] using (W.S^n : H →L[ℂ] H).le_opNorm (e k))

lemma beta_le_norm (n : ℕ) : W.beta n≤‖W.S^n‖ := by
  simpa using W.ratio_le_norm n 0

lemma norm_le_ratio_bound (n : ℕ) {C : ℝ} (hC : 0≤C)
    (h : ∀ k, W.beta (k+n)/W.beta k≤C) : ‖W.S^n‖≤C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro x
  let y : H := (W.S^n : H →L[ℂ] H) x
  have hsum : ∑ k∈range n,‖y k‖^2=0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have H := W.pow_coord_zero x n k (Finset.mem_range.mp hk)
    change y k=0 at H
    rw [H,norm_zero,zero_pow (by decide : (2:ℕ)≠0)]
  have he := (sum2 y).sum_add_tsum_nat_add n
  rw [hsum,zero_add] at he
  have hpoint (k : ℕ) : ‖y (k+n)‖^2≤C^2*‖x k‖^2 := by
    have E := W.pow_coord x n k
    change y (k+n)=_ at E
    rw [E,norm_mul,Complex.norm_real,Real.norm_of_nonneg (div_nonneg (W.beta_pos _).le (W.beta_pos _).le),mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_nonneg (W.beta_pos _).le (W.beta_pos _).le) (h k) 2) (sq_nonneg _)
  have he2 := (Summable.of_nonneg_of_le (fun k=>sq_nonneg _) hpoint ((sum2 x).mul_left _)).tsum_le_tsum hpoint ((sum2 x).mul_left _)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg x))).mp
  change ‖y‖^2≤(C*‖x‖)^2
  rw [norm2 y,← he,mul_pow, norm2 x,← tsum_mul_left]
  exact he2

end Weights
end
end Bourhim
