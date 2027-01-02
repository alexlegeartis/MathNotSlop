import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.FieldSimp
open Filter Topology Finset
namespace GG
lemma no_periodic (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i)
    (h : Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * ∑ i ∈ range n, p i) atTop (𝓝 0))
    (d : ℕ) (hd : 0<d) (c : ℝ) (hc : 0<c)
    (ht : Tendsto (fun k => p (d*k)) atTop (𝓝 c)) : False := by
  have H : Tendsto (fun n : ℕ => d*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hd) tendsto_id
  have l := (h.comp H).const_mul (d:ℝ)
  rw [mul_zero] at l
  apply hc.not_ge
  apply le_of_tendsto_of_tendsto ht.cesaro l
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hs : ∑ i ∈ range n, p (d*i) ≤ ∑ i ∈ range (d*n), p i := by
    rw [←sum_image (g:=fun i => d*i) (f:=p) (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hd he)]
    apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hp i)
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hi) hd)
  change (n:ℝ)⁻¹ * _ ≤ (d:ℝ) * (((d*n:ℕ):ℝ)⁻¹ * _)
  rw [Nat.cast_mul,mul_inv_rev,←mul_assoc, mul_comm (d:ℝ),mul_assoc (n:ℝ)⁻¹,
    inv_mul_cancel₀ (by positivity : (d:ℝ) ≠ 0),mul_one]
  exact mul_le_mul_of_nonneg_left hs (by positivity)
lemma hit_convolution (a b : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (hs : Summable a)
    (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 1) (ht : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun n => ∑ k ∈ range (n+1), a k * b (n-k)) atTop (𝓝 0) := by
  let f (n k : ℕ) := if k ≤ n then a k * b (n-k) else 0
  have l (k : ℕ) : Tendsto (fun n => f n k) atTop (𝓝 (0:ℝ)) := by
    have H := (ht.comp (tendsto_sub_atTop_nat k)).const_mul (a k)
    rw [mul_zero] at H
    exact H.congr' ((eventually_ge_atTop k).mono fun n hn => (if_pos hn).symm)
  have u : ∀ᶠ n in atTop, ∀ k, ‖f n k‖ ≤ a k := by
    refine Eventually.of_forall fun n k => ?_
    unfold f
    split
    · rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (ha k) (hb _).1)]
      exact mul_le_of_le_one_right (ha k) (hb _).2
    rw [norm_zero]; exact ha k
  have H := tendsto_tsum_of_dominated_convergence (f:=f) (g:=fun _ => (0:ℝ)) hs l u
  rw [tsum_zero] at H
  apply H.congr'
  refine Eventually.of_forall fun n => ?_
  change ∑' k, f n k = _
  rw [tsum_eq_sum (s:=range (n+1)) (fun k hk => if_neg (by simp at hk; omega : ¬ k ≤ n))]
  exact sum_congr rfl fun k hk => if_pos (by have := mem_range.mp hk; omega)
end GG
