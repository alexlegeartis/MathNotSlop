import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
open Filter Topology Real
namespace LeadersScalar
lemma no_top {a b τ : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (bt : Tendsto b atTop (𝓝 0)) (ht : Tendsto τ atTop (𝓝 0))
    (hp : ∀ j, 0 < τ j) (hu : ∀ j, τ j ≤ 1)
    (key : ∀ j n : ℕ, 0 < n → a n ≤ (1-τ j)^n + n*τ j*b n) :
    liminf a atTop ≤ 0 := by
  refine liminf_le_of_le (isBoundedUnder_of ⟨0,ha⟩) ?_
  intro u huu
  by_contra! h
  obtain ⟨K,hK,he⟩ : ∃ K : ℝ, 0 < K ∧ exp (-K) < u := by
    have ht' : Tendsto (fun x : ℝ => exp (-x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    exact ((eventually_gt_atTop (0:ℝ)).and (ht'.eventually (gt_mem_nhds h))).exists
  let N := fun j => ⌈K / τ j⌉₊
  have hN : Tendsto N atTop atTop := by
    refine tendsto_atTop.2 fun m => ?_
    have ht0 : Tendsto (fun j => (m:ℝ)*τ j) atTop (𝓝 0) := by simpa using ht.const_mul (m:ℝ)
    filter_upwards [ht0.eventually (gt_mem_nhds hK)] with j hj
    have hle : (m:ℝ) ≤ (N j:ℝ) := ((le_div_iff₀ (hp j)).mpr hj.le).trans (Nat.le_ceil _)
    exact_mod_cast hle
  have ht' : Tendsto (fun j => exp (-K)+(K+1)*b (N j)) atTop (𝓝 (exp (-K))) := by
    simpa using (tendsto_const_nhds (x:=exp (-K))).add ((bt.comp hN).const_mul (K+1))
  obtain ⟨j,⟨hl,hn⟩,hs⟩ := ((hN.eventually (huu.and (eventually_gt_atTop 0))).and
    (ht'.eventually (gt_mem_nhds he))).exists
  have lo : K ≤ (N j : ℝ)*τ j := (div_le_iff₀ (hp j)).mp (Nat.le_ceil _)
  have up : (N j : ℝ)*τ j ≤ K+1 := by
    have hh : (N j : ℝ) < K/τ j+1 := Nat.ceil_lt_add_one (div_nonneg hK.le (hp j).le)
    have hmul := (lt_div_iff₀ (hp j)).mp (show (N j : ℝ)-1 < K/τ j by linarith)
    linarith [hu j]
  have hpw : (1-τ j)^(N j) ≤ exp (-K) := by
    calc
      _ ≤ exp (-τ j) ^ (N j) := pow_le_pow_left₀ (sub_nonneg.mpr (hu j))
        (by linarith [Real.add_one_le_exp (-τ j)]) _
      _ ≤ _ := by rw [← Real.exp_nat_mul, Real.exp_le_exp]; linarith
  exact (not_lt_of_ge (hl.trans ((key j _ hn).trans
    (add_le_add hpw (mul_le_mul_of_nonneg_right up (hb _)))))) hs
end LeadersScalar
