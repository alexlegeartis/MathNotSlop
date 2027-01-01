import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
namespace HardySupport
noncomputable section

theorem weights : ∃ c : ℕ → ℝ, (∀ j, 0 < c j) ∧ Summable c ∧
    ∀ a : ℝ, 0 < a → a < 1 → ¬ Summable (fun j => (c j)^a) := by
  let p (k : ℕ) : ℝ := 1 + 1/((k:ℝ)+1)
  let f (k n : ℕ) : ℝ := 1 / |(n:ℝ)+1| ^ p k
  have hp (k : ℕ) : 1 < p k := lt_add_of_pos_right _ (by positivity)
  have hf (k : ℕ) : Summable (f k) := (Real.summable_one_div_nat_add_rpow 1 (p k)).mpr (hp k)
  have hpos (k n : ℕ) : 0 < f k n := by unfold f; positivity
  let M (k : ℕ) := ∑' n, f k n
  have hm (k : ℕ) : 0 < M k := (hf k).tsum_pos (fun n => (hpos k n).le) 0 (hpos k 0)
  let b (k : ℕ) := (1/2:ℝ)^k / M k
  have hb (k : ℕ) : 0 < b k := div_pos (by positivity) (hm k)
  let u (x : ℕ × ℕ) := b x.1 * f x.1 x.2
  have hu (x : ℕ × ℕ) : 0 < u x := mul_pos (hb _) (hpos _ _)
  have hs : Summable u := by
    have hnon : 0≤u := fun x=>(hu x).le
    apply (summable_prod_of_nonneg hnon).mpr
    refine ⟨fun k => (hf k).mul_left (b k),?_⟩
    have e (k : ℕ) : (∑' n, u (k,n)) = (1/2:ℝ)^k := by
      change (∑' n, b k * f k n) = _
      rw [tsum_mul_left]
      exact div_mul_cancel₀ _ (hm k).ne'
    simp_rw [e]
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine ⟨u ∘ Nat.pairEquiv.symm, fun n => hu _, Nat.pairEquiv.symm.summable_iff.mpr hs, ?_⟩
  intro a ha ha1 h
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (sub_pos.mpr ha1)
  have hpa : p k * a < 1 := by
    unfold p
    have ht : 0 < 1/((k:ℝ)+1) := by positivity
    nlinarith
  have hv : Summable (fun x => (u x)^a) := Nat.pairEquiv.symm.summable_iff.mp h
  have hw := ((summable_prod_of_nonneg (f := fun x => (u x)^a)
    (fun x => Real.rpow_nonneg (hu x).le a)).mp hv).1 k
  have he (n : ℕ) : (b k ^ a)⁻¹ * (u (k,n))^a = 1 / |(n:ℝ)+1| ^ (p k * a) := by
    change (b k ^ a)⁻¹ * (b k * f k n)^a = _
    rw [Real.mul_rpow (hb k).le (hpos k n).le, inv_mul_cancel_left₀ (Real.rpow_pos_of_pos (hb k) a).ne']
    unfold f
    rw [Real.div_rpow zero_le_one (by positivity), Real.one_rpow, Real.rpow_mul (abs_nonneg _)]
  have hh := hw.mul_left ((b k ^ a)⁻¹)
  simp_rw [he] at hh
  exact (not_lt.mpr hpa.le) ((Real.summable_one_div_nat_add_rpow 1 (p k * a)).mp hh)
end
end HardySupport
