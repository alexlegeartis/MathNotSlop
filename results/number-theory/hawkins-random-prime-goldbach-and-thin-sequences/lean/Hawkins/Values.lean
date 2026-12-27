import Hawkins.Sequences

noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology
namespace Hawkins

open Real (log)

open scoped Classical in
/-- The set of distinct surviving values at most x, independent of multiplicity. -/
def values (t : ℕ → ℕ) (ω : Ω) (x : ℕ) :=
  (range (x+1)).filter (fun p => RandomPrime ω p ∧ ∃ i, t i = p)

lemma mem_values {t : ℕ → ℕ} {ω : Ω} {x p : ℕ} :
    p ∈ values t ω x ↔ p ≤ x ∧ RandomPrime ω p ∧ ∃ i, t i = p := by
  simp [values]

open scoped Classical in
def indices (t : ℕ → ℕ) (ω : Ω) (n : ℕ) :=
  (range n).filter (fun i => RandomPrime ω (t i))

lemma count_card (t : ℕ → ℕ) (ω : Ω) (n : ℕ) :
    count t ω n = ((indices t ω n).card : ℝ) := by
  classical
  rw [indices, ← sum_boole]
  unfold count total
  apply sum_congr rfl
  intro i _
  rw [← indicator_one]
  by_cases hi : 2 ≤ t i
  · rw [indicator, if_pos hi]
    rcases X_cases (t i-2) ω with h|h <;> simp [indicator, hi, h]
  · simp [indicator, hi]

variable {t : ℕ → ℕ}

lemma Growing.above (ht : Growing t) (x : ℕ) : ∃ i, x < t i :=
  (ht.top.eventually_gt_atTop x).exists

/-- First index beyond x. This makes sense even before the increasing tail. -/
def cut (ht : Growing t) (x : ℕ) := Nat.find (ht.above x)

lemma lt_cut (ht : Growing t) {x i : ℕ} (hi : i < cut ht x) : t i ≤ x :=
  le_of_not_gt (Nat.find_min (ht.above x) hi)

lemma cut_lt (ht : Growing t) (x : ℕ) : x < t (cut ht x) := Nat.find_spec (ht.above x)

lemma cut_top (ht : Growing t) : Tendsto (cut ht) atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [eventually_ge_atTop ((range n).sup t)] with x hx
  exact le_of_not_gt fun h => (cut_lt ht x).not_ge ((le_sup (mem_range.mpr h)).trans hx)

lemma Growing.monotone_tail (ht : Growing t) : ∃ k, StrictMonoOn t (Set.Ici k) := by
  obtain ⟨k,hk,_⟩ := ht.tail
  refine ⟨k, fun i hi j hj hij => ?_⟩
  change k ≤ i at hi
  change k ≤ j at hj
  simpa only [Nat.sub_add_cancel hi, Nat.sub_add_cancel hj] using
    hk (show i-k < j-k by omega)

/-- Discarding early repetitions changes the number of hits by at most k. -/
lemma values_bounds (ht : Growing t) {k : ℕ} (hk : StrictMonoOn t (Set.Ici k))
    (ω : Ω) (x : ℕ) (hx : k ≤ cut ht x) :
    count t ω (cut ht x) - k ≤ ((values t ω x).card : ℝ) ∧
    ((values t ω x).card : ℝ) ≤ count t ω (cut ht x) := by
  let S := indices t ω (cut ht x)
  have mem (i : ℕ) : i ∈ S ↔ i < cut ht x ∧ RandomPrime ω (t i) := by simp [S, indices]
  have he : S.image t = values t ω x := by
    ext p
    rw [mem_values, mem_image]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨lt_cut ht ((mem i).mp hi).1, ((mem i).mp hi).2, i, rfl⟩
    · rintro ⟨hp,hp',i,rfl⟩
      refine ⟨i,(mem i).mpr ⟨?_,hp'⟩,rfl⟩
      by_contra! hi
      exact (cut_lt ht x).not_ge ((hk.monotoneOn hx (hx.trans hi) hi).trans hp)
  have hi : Set.InjOn t (↑(S \ range k) : Set ℕ) := by
    apply hk.injOn.mono
    intro i h
    change i ∈ S \ range k at h
    exact le_of_not_gt fun h' => (Finset.mem_sdiff.mp h).2 (mem_range.mpr h')
  have hs : (S \ range k).card ≤ (S.image t).card := by
    rw [← card_image_of_injOn hi]
    exact card_le_card (image_mono t sdiff_subset)
  have h := (card_le_card_sdiff_add_card (s := S) (t := range k)).trans (Nat.add_le_add_right hs _)
  rw [card_range] at h
  rw [count_card, ← he, sub_le_iff_le_add]
  exact ⟨by exact_mod_cast h, Nat.cast_le.mpr card_image_le⟩

lemma values_limit (ht : Growing t) {B : ℕ → ℝ} (hB : Tendsto B atTop atTop)
    {ω : Ω} (hc : Tendsto (fun n => count t ω n / B n) atTop (𝓝 1)) :
    Tendsto (fun x => ((values t ω x).card : ℝ) / B (cut ht x)) atTop (𝓝 1) := by
  obtain ⟨k,hk⟩ := ht.monotone_tail
  have hu := hc.comp (cut_top ht)
  have hh := hB.comp (cut_top ht)
  have hl := hu.sub (hh.const_div_atTop k)
  rw [sub_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [(cut_top ht).eventually_ge_atTop k, hh.eventually_ge_atTop 0] with x hx hb
    simp only [Function.comp_apply, ← sub_div]
    exact div_le_div_of_nonneg_right (values_bounds ht hk ω x hx).1 hb
  · filter_upwards [(cut_top ht).eventually_ge_atTop k, hh.eventually_ge_atTop 0] with x hx hb
    exact div_le_div_of_nonneg_right (values_bounds ht hk ω x hx).2 hb

/-- Inverting t after applying a monotone scale s, e.g. a root or a logarithm. -/
lemma cut_ratio (ht : Growing t) {s : ℕ → ℝ} {c : ℝ}
    (hs : ∀ i j : ℕ, 1 ≤ i → i ≤ j → s i ≤ s j)
    (h : Tendsto (fun n => s (t n) / n) atTop (𝓝 c)) :
    Tendsto (fun x => s x / cut ht x) atTop (𝓝 c) := by
  have hl : Tendsto (fun n : ℕ => s (t (n-1)) / n) atTop (𝓝 c) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    have H := h.div (shift_ratio 1) one_ne_zero
    rw [div_one] at H
    refine H.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Pi.div_apply, Nat.add_sub_cancel]
    rw [div_div_div_cancel_right₀ (by positivity : (n:ℝ) ≠ 0)]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (hl.comp (cut_top ht)) (h.comp (cut_top ht))
  · have hw := ht.top.comp ((tendsto_sub_atTop_nat 1).comp (cut_top ht))
    filter_upwards [hw.eventually_ge_atTop 1, (cut_top ht).eventually_ge_atTop 1] with x h₁ h₂
    exact div_le_div_of_nonneg_right (hs _ _ h₁ (lt_cut ht (show cut ht x - 1 < cut ht x by omega)))
      (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with x hx
    exact div_le_div_of_nonneg_right (hs _ _ hx (cut_lt ht x).le) (by positivity)

end Hawkins
