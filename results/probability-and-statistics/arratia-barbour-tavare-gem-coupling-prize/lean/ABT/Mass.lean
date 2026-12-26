import ABT.Comparison

/-! Pathwise integer endpoints and total masses of the two marginal processes. -/
noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace ABT

def blockSize (a : Cycles) (i : ℕ) := (a i).1 + (a i).2

lemma first_size (b : Bool) (m : ℕ) (x : ℝ) (w : Ω) :
    blockSize (cycles b m x w) 0 = m - last m (w 0) := by
  obtain ⟨h,h'⟩ := mid_bounds b m x (w 0)
  simp only [blockSize,cycles,drops]
  omega

/-- In particular all partial sums up to an even endpoint agree on every tape. -/
theorem endpoints (m : ℕ) (x : ℝ) (w : Ω) :
    blockSize (cycles true m x w) = blockSize (cycles false m x w) := by
  funext i
  induction i generalizing m x w with
  | zero => rw [first_size,first_size]
  | succ i ih => exact ih _ _ _

theorem cycles_mass (b : Bool) (m : ℕ) (x : ℝ) (w : Ω) :
    HasSum (fun i ↦ (blockSize (cycles b m x w) i : ℝ)) m := by
  induction m using Nat.strong_induction_on generalizing x w with
  | h m ih =>
    by_cases hm : m = 0
    · simp [hm,cycles_zero,blockSize]
    have h := last_lt (Nat.pos_of_ne_zero hm) (w 0)
    rw [← hasSum_nat_add_iff' 1, sum_range_one,first_size,Nat.cast_sub h.le,sub_sub_cancel]
    exact ih _ h (finish m x (w 0)) (tl w)

lemma gem_nn (w : Ω) (i : ℕ) : 0 ≤ (gem w i).1 ∧ 0 ≤ (gem w i).2 := by
  induction i generalizing w with
  | zero => exact ⟨sub_nonneg.mpr (top _),mul_nonneg (lo _) (sub_nonneg.mpr (top _))⟩
  | succ i ih =>
    have h := mul_nonneg (lo (w 0).1) (lo (w 0).2)
    exact ⟨mul_nonneg h (ih (tl w)).1,mul_nonneg h (ih (tl w)).2⟩

lemma zero_term (w : Ω) (i : ℕ) :
    term (some false) 0 1 w i = (gem w i).1 + (gem w i).2 := by
  rw [← two_eq,cycles_zero]
  simp [twoTerms, abs_of_nonneg (gem_nn w i).1, abs_of_nonneg (gem_nn w i).2]

/-- The bound on total cost from a purely continuous start is sharp. -/
theorem gem_mass : ∀ᵐ w : Ω, HasSum (fun i ↦ (gem w i).1 + (gem w i).2) 1 := by
  let f := total (some false) 0 1
  have i : Integrable f := int_total _ _ zero_le_one
  have a : ∀ w, f w ≤ 1 := by
    intro w; simpa [budget,f] using total_bound (some false) 0 zero_le_one w
  have b : 1 ≤ ∫ w, f w := natural_lower 0 zero_le_one
  have j : Integrable (fun w ↦ 1 - f w) := (integrable_const _).sub i
  have he : (∫ w, 1 - f w) = 0 := by
    have h := integral_mono i (integrable_const 1) a
    rw [integral_sub (integrable_const _) i]
    simp at h ⊢
    linarith
  have h := (integral_eq_zero_iff_of_nonneg (fun w ↦ sub_nonneg.mpr (a w)) j).mp he
  filter_upwards [h] with w hw
  have hf : f w = 1 := (sub_eq_zero.mp hw).symm
  have hs : HasSum (term (some false) 0 1 w) (f w) := (term_sum _ _ zero_le_one _).hasSum
  rw [hf] at hs
  simp_rw [← zero_term]
  exact hs

end ABT
