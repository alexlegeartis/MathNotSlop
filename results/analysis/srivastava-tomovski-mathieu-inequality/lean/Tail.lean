import KernelCalculus
import Mathlib.Analysis.Complex.ExponentialBounds
namespace ST
noncomputable def cap (x : ℝ) := (6/5:ℝ)*x^5*Real.exp (-((x^2-1)/2))

lemma cap_step {x : ℝ} (hx : 6 ≤ x) : cap (x+1) ≤ cap x / 200 := by
  have he : (2.718:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.718) he 6
  rw [← Real.exp_nat_mul] at hp
  have hs : 440 ≤ Real.exp (x+1/2) := by
    calc
      _ ≤ Real.exp (6 * (1:ℝ)) * Real.exp (1/2) := by
        norm_num at hp
        have h := mul_le_mul hp (Real.add_one_le_exp (1/2)) (by norm_num) (Real.exp_pos _).le
        norm_num at h ⊢
        linarith
      _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have hb : 200*(x+1)^5 ≤ x^5 * Real.exp (x+1/2) := by
    have h := pow_le_pow_left₀ (by linarith : 0 ≤ x+1)
      (by linarith : x+1 ≤ (7/6)*x) 5
    rw [mul_pow] at h
    nlinarith only [h, mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ x^5),
      show 0 ≤ x^5 by positivity]
  unfold cap
  rw [show -((x^2-1)/2) = x+1/2 + (-(((x+1)^2-1)/2)) by ring, Real.exp_add]
  linarith only [mul_le_mul_of_nonneg_right hb (Real.exp_pos (-(((x+1)^2-1)/2))).le]
end ST

namespace ST
lemma cap_start : cap 6 < 1/4000 := by
  have he : (2.718:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.718) he 35
  rw [← Real.exp_nat_mul] at hp
  have he2 : (37324800:ℝ)^2 < Real.exp ((6^2-1)/2)^2 := by
    rw [← Real.exp_nat_mul]
    norm_num at hp ⊢
    linarith
  have h : (37324800:ℝ) < Real.exp ((6^2-1)/2) := by
    nlinarith [Real.exp_pos (((6:ℝ)^2-1)/2)]
  unfold cap
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
  linarith
end ST
namespace ST
theorem scaled_exp_anti {s t c : ℝ} (hs : 0 < s) (h : s ≤ t) (hc : 2 ≤ c*s) :
    t^2 * Real.exp (-c*t) ≤ s^2 * Real.exp (-c*s) := by
  let u := c*(t-s)/2
  have h1 : t ≤ s * Real.exp u := by
    have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp u) hs.le
    have hp := mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr h)
    unfold u at he
    linarith only [he,hp]
  have h2 := pow_le_pow_left₀ (hs.le.trans h) h1 2
  calc
    _ ≤ (s * Real.exp u)^2 * Real.exp (-c*t) :=
      mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = _ := by
      rw [mul_pow, sq (Real.exp u), mul_assoc, ← Real.exp_add, ← Real.exp_add]
      congr 2
      unfold u
      ring

theorem large_term {t n : ℝ} (ht : 6/5 ≤ t) (hn : 2 ≤ n) :
    t^2 * Real.exp (-(n^2-1)*t) ≤ 36/25 * Real.exp (-(n^2-1)*(6/5)) := by
  rw [show (36:ℝ)/25 = (6/5)^2 by norm_num]
  exact scaled_exp_anti (by norm_num) ht (by nlinarith)
end ST

namespace ST
open Set Filter
open scoped Topology
noncomputable section
/-- Geometric majorant for the entire tail, not just its first omitted term. -/
theorem cap_geometric (k : ℕ) : cap ((k:ℝ)+6) ≤ cap 6 * (1/200:ℝ)^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hh := cap_step (x:=(k:ℝ)+6) (by linarith [Nat.cast_nonneg (α:=ℝ) k])
    push_cast
    rw [show (k:ℝ)+1+6=(k:ℝ)+6+1 by ring,pow_succ]
    linarith
theorem cap_nonneg (x : ℝ) (hx : 0≤x) : 0≤cap x := by unfold cap; positivity

theorem cap_summable : Summable (fun k : ℕ => cap ((k:ℝ)+6)) :=
  Summable.of_nonneg_of_le (fun k=>cap_nonneg _ (by positivity)) cap_geometric
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/200) (by norm_num)).mul_left _)

theorem cap_sum_bound : (∑' k : ℕ, cap ((k:ℝ)+6)) < 1/1000 := by
  have hh := Summable.tsum_le_tsum cap_geometric cap_summable
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/200) (by norm_num)).mul_left (cap 6))
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hh
  norm_num at hh
  linarith [cap_start]

end
end ST
