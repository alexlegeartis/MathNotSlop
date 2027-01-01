import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic
theorem polyTail (K : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ q : ℝ, 0 ≤ q → q ≤ 3/4 →
    Summable (fun e : ℕ => if e < 2 then 0 else ((e:ℝ)+1)^K*q^e) ∧
    (∑' e : ℕ, if e < 2 then 0 else ((e:ℝ)+1)^K*q^e) ≤ D*q^2 := by
  let g := fun e : ℕ => ((e:ℝ)+1)^K*(3/4:ℝ)^e
  have h := summable_pow_mul_geometric_of_norm_lt_one K (r:=(3/4:ℝ)) (by norm_num)
  have hg : Summable g := by
    have hh := ((summable_nat_add_iff 1).2 h).mul_right (4/3:ℝ)
    apply hh.congr
    intro n
    dsimp [g]
    rw [pow_succ (3/4:ℝ) n]
    push_cast
    ring
  refine ⟨(∑' n, g n)*(16/9), mul_nonneg (tsum_nonneg (fun n => by unfold g; positivity)) (by norm_num), ?_⟩
  intro q hq hu
  let f := fun e : ℕ => if e < 2 then 0 else ((e:ℝ)+1)^K*q^e
  have hb (e : ℕ) : f e ≤ g e * (16/9 * q^2) := by
    by_cases he : e < 2
    · simp only [f,if_pos he,g]; positivity
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt he)
    simp only [f,if_neg he,g,pow_add]
    calc
      _ ≤ ((↑(2+n):ℝ)+1)^K*(q^2*(3/4:ℝ)^n) := by gcongr
      _ = _ := by ring
  have hs := hg.mul_right (16/9 * q^2)
  have hf := Summable.of_nonneg_of_le (fun e => show 0 ≤ f e by unfold f; split <;> positivity) hb hs
  refine ⟨hf,(Summable.tsum_le_tsum hb hf hs).trans_eq ?_⟩
  rw [hg.tsum_mul_right]; ring
