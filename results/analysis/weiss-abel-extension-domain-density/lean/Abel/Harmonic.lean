import Mathlib.Analysis.PSeries

/-!
# A discrete estimate uniform in the location of a pole

If m distinct integers remain, one is at distance at least (m-1)/2 from
the pole. Removing such a point at each step leaves just one exceptional term.
-/

noncomputable section
open Finset Filter Topology

namespace Abel

def H (n : ℕ) : ℝ := ∑ i ∈ range n, 1 / ((i : ℝ) + 1)

lemma H_mono : Monotone H := by
  intro m n h
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun i _ _ => by positivity)

lemma H_top : Tendsto H atTop atTop := Real.tendsto_sum_range_one_div_nat_succ_atTop

lemma exists_upper (m : ℕ) : ∃ n, m ≤ n ∧ 2 * H m ≤ H n :=
  ((eventually_ge_atTop m).and (H_top.eventually (eventually_ge_atTop (2 * H m)))).exists

/-- A common choice of upper endpoint, independent of the vector and the operator. -/
def upper (m : ℕ) := Nat.find (exists_upper m)

lemma upper_spec (m : ℕ) : m ≤ upper m ∧ 2 * H m ≤ H (upper m) :=
  Nat.find_spec (exists_upper m)

private lemma farthest (s : ℝ) {t : Finset ℕ} (ht : t.Nonempty) :
    ∃ i ∈ t, (t.card : ℝ) - 1 ≤ 2 * |s - (i + 1 : ℝ)| := by
  let l := t.min' ht
  let r := t.max' ht
  have hl : l ∈ t := min'_mem _ _
  have hr : r ∈ t := max'_mem _ _
  have h : t.card ≤ r + 1 - l := by
    rw [← Nat.card_Icc]
    exact card_le_card fun i hi => mem_Icc.mpr ⟨min'_le _ _ hi, le_max' _ _ hi⟩
  have h' : (t.card : ℝ) + l ≤ (r : ℝ) + 1 := by
    have hlr : l ≤ r := min'_le _ _ hr
    exact_mod_cast (show t.card + l ≤ r + 1 by omega)
  rcases le_total (s - (l + 1 : ℝ)) (r + 1 - s) with hsr|hsl
  · exact ⟨r, hr, by linarith only [h', hsr, neg_le_abs (s - (r + 1 : ℝ))]⟩
  · exact ⟨l, hl, by linarith only [h', hsl, le_abs_self (s - (l + 1 : ℝ))]⟩

/-- For one term use the uniform bound, and for all others the divided difference. -/
theorem harmonic_bound (s : ℝ) (g : ℕ → ℝ) {D δ : ℝ} (hD : 0 ≤ D) (hδ : 0 ≤ δ)
    (t : Finset ℕ) (one : ∀ i ∈ t, g i ≤ D)
    (off : ∀ i ∈ t, |s - (i + 1 : ℝ)| * g i ≤ δ) :
    ∑ i ∈ t, g i ≤ D + 4 * δ * H t.card := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    rcases t.eq_empty_or_nonempty with he|ht
    · simp [he, H, hD]
    obtain ⟨i, hi, hf⟩ := farthest s ht
    by_cases hc : t.card = 1
    · obtain ⟨j, rfl⟩ := card_eq_one.mp hc
      simp only [sum_singleton, card_singleton, H, sum_range_one, Nat.cast_zero, zero_add, div_one]
      linarith only [one j (mem_singleton_self _), hδ]
    have h₂ : 2 ≤ t.card := by have := card_pos.mpr ht; omega
    have hd : (t.card : ℝ) ≤ 4 * |s - (i + 1 : ℝ)| := by
      linarith only [hf, show (2 : ℝ) ≤ t.card by exact_mod_cast h₂]
    have hp : 0 < (t.card : ℝ) := by exact_mod_cast card_pos.mpr ht
    have hgi : g i ≤ 4 * δ * (1 / (t.card : ℝ)) := by
      rcases le_total (g i) 0 with h|h
      · exact h.trans (by positivity)
      rw [← mul_div_assoc, mul_one, le_div_iff₀ hp]
      linarith only [off i hi, mul_le_mul_of_nonneg_right hd h]
    have hr := ih (t.erase i) (erase_ssubset hi)
      (fun j hj => one j (mem_of_mem_erase hj)) (fun j hj => off j (mem_of_mem_erase hj))
    rw [← sum_erase_add t g hi, ← card_erase_add_one hi, H, sum_range_succ]
    rw [← card_erase_add_one hi, Nat.cast_add, Nat.cast_one] at hgi
    unfold H at hr
    linarith only [hr, hgi]

end Abel
