import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open Filter Topology Finset
namespace CatalanConv
variable {v w S T x : ℕ → ℝ} {c : ℝ}

lemma moment_small (hw : ∀ j, 0 < w j) (hx : ∀ j, 0 ≤ x j)
    (hu : Tendsto x atTop atTop) (hs : ∀ n : ℕ, HasSum (fun j => w j * x j ^ n) (S n))
    (j : ℕ) : Tendsto (fun n => x j ^ n / S n) atTop (𝓝 0) := by
  obtain ⟨k,hk⟩ := (hu.eventually (eventually_gt_atTop (x j))).exists
  have hp := (hx j).trans_lt hk
  have H := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (hx j) hp.le)
    ((div_lt_one hp).mpr hk)).div_const (w k)
  rw [zero_div] at H
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H ?_ ?_
  all_goals
    filter_upwards with n
    have B : w k * x k ^ n ≤ S n := by
      rw [← (hs n).tsum_eq]
      exact (hs n).summable.le_tsum k (fun i _ => mul_nonneg (hw i).le (pow_nonneg (hx i) n))
    have hpos := mul_pos (hw k) (pow_pos hp n)
  · exact div_nonneg (pow_nonneg (hx j) n) (hpos.le.trans B)
  · change x j ^ n / S n ≤ (x j / x k)^n/w k
    rw [div_pow,div_div, mul_comm (x k ^ n)]
    exact div_le_div_of_nonneg_left (pow_nonneg (hx j) n) hpos B

lemma weighted_upper (hx : ∀ j, 0 ≤ x j) (hs : ∀ n : ℕ, HasSum (fun j => w j*x j^n) (S n))
    (ht : ∀ n : ℕ, HasSum (fun j => v j*x j^n) (T n))
    (hp : ∀ᶠ n in atTop, 0 < S n)
    (hsmall : ∀ j, Tendsto (fun n : ℕ => x j^n/S n) atTop (𝓝 0))
    {a b : ℝ} (hab : a < b) (h : ∀ᶠ j in atTop, v j ≤ a*w j) :
    ∀ᶠ n in atTop, T n / S n < b := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  have L : Tendsto (fun n : ℕ => ∑ j ∈ range N, (v j-a*w j)*(x j^n/S n)) atTop (𝓝 0) := by
    have H (j : ℕ) : Tendsto (fun n : ℕ => (v j-a*w j)*(x j^n/S n)) atTop (𝓝 0) := by
      simpa using (hsmall j).const_mul (v j-a*w j)
    simpa using tendsto_finsetSum (range N) (fun j _ => H j)
  filter_upwards [hp,L.eventually_lt_const (sub_pos.mpr hab)] with n hn hL
  have H := (ht n).sub ((hs n).mul_left a)
  have G := (hasSum_nat_add_iff' (f:=fun j => v j*x j^n - a*(w j*x j^n)) N).mpr H
  have E : T n - a*S n - ∑ j ∈ range N, (v j*x j^n - a*(w j*x j^n)) ≤ 0 := by
    refine hasSum_le ?_ G hasSum_zero
    intro i
    apply sub_nonpos.mpr
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (hN (i+N) (by omega)) (pow_nonneg (hx _) _)
  change (∑ j ∈ range N, (v j-a*w j)*(x j^n/S n)) < b-a at hL
  have eq : (∑ j ∈ range N, (v j*x j^n - a*(w j*x j^n))) / S n < b-a := by
    simp only [div_eq_mul_inv,Finset.sum_mul] at hL ⊢
    simpa only [sub_mul,mul_assoc] using hL
  rw [div_lt_iff₀ hn] at eq ⊢
  linarith

lemma weighted_transfer (hx : ∀ j, 0 ≤ x j) (hw : ∀ᶠ j in atTop, 0 < w j)
    (hs : ∀ n : ℕ, HasSum (fun j => w j*x j^n) (S n))
    (ht : ∀ n : ℕ, HasSum (fun j => v j*x j^n) (T n))
    (hp : ∀ᶠ n in atTop, 0 < S n)
    (hsmall : ∀ j, Tendsto (fun n : ℕ => x j^n/S n) atTop (𝓝 0))
    (h : Tendsto (fun j => v j/w j) atTop (𝓝 c)) :
    Tendsto (fun n => T n/S n) atTop (𝓝 c) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨b,hab,hbc⟩ := exists_between ha
    have H := weighted_upper (v:=fun j => -v j) (T:=fun n => -T n) hx hs
      (fun n => by simpa only [neg_mul] using (ht n).neg) hp hsmall (neg_lt_neg hab)
      (by
        filter_upwards [hw,h.eventually_const_lt hbc] with j hj h'
        rw [neg_mul]
        exact neg_le_neg ((lt_div_iff₀ hj).mp h').le)
    simpa only [neg_div,neg_lt_neg_iff] using H
  · intro b hb
    obtain ⟨a,hca,hab⟩ := exists_between hb
    exact weighted_upper hx hs ht hp hsmall hab (by
      filter_upwards [hw,h.eventually_lt_const hca] with j hj h'
      exact ((div_lt_iff₀ hj).mp h').le)
end CatalanConv
