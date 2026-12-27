import Hawkins.Pairs

noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology
namespace Hawkins

open Real (log)

lemma half_ratio :
    Tendsto (fun n : ℕ => ((n/2 : ℕ) : ℝ) / n) atTop (𝓝 (1/2 : ℝ)) := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1
  have hl := (tendsto_const_nhds (x := (1/2 : ℝ))).sub ht
  rw [sub_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have h : (n:ℝ) ≤ 2 * ((n/2 : ℕ) : ℝ) + 2 := by
      exact_mod_cast (show n ≤ 2 * (n/2) + 2 by omega)
    field_simp
    linarith
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have h : 2 * ((n/2 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show 2 * (n/2) ≤ n by omega)
    field_simp
    linarith

lemma shift_ratio (k : ℕ) : Tendsto (fun n : ℕ => ((n+k : ℕ) : ℝ) / n) atTop (𝓝 1) := by
  have ht := ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop k).const_add 1
  rw [add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  push_cast
  field_simp

lemma log_ratio {t : ℕ → ℕ} {c : ℝ} (ht : Tendsto t atTop atTop)
    (h : Tendsto (fun n => (t n : ℝ) / n) atTop (𝓝 c)) (hc : c ≠ 0) :
    Tendsto (fun n => log (t n) / log n) atTop (𝓝 1) := by
  apply ratio_one (c := log c) _ log_top
  refine (h.log hc).congr' ?_
  filter_upwards [ht.eventually_gt_atTop 0, eventually_gt_atTop 0] with n h₁ h₂
  exact Real.log_div (by positivity) (by positivity)

lemma half_top : Tendsto (fun n : ℕ => n / 2) atTop atTop :=
  Nat.tendsto_div_const_atTop (by decide)

lemma half_log : Tendsto (fun n : ℕ => log (n/2 : ℕ) / log n) atTop (𝓝 1) :=
  log_ratio half_top half_ratio (by norm_num)

lemma half_hits {ω : Ω} (hp : Tendsto (fun n => hits n ω * log n / n) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => hits (n/2) ω * log n / n) atTop (𝓝 (1/2 : ℝ)) := by
  have h := ((hp.comp half_top).mul half_ratio).div half_log one_ne_zero
  rw [one_mul, div_one] at h
  refine h.congr' ?_
  filter_upwards [half_top.eventually_gt_atTop 0, (log_top.comp half_top).eventually_ne_atTop 0,
    log_top.eventually_ne_atTop 0] with n hn h₁ h₂
  simp only [Function.comp_apply, Pi.div_apply] at *
  field_simp

lemma boundary_limit {ω : Ω} {b : ℕ → ℕ}
    (hp : Tendsto (fun n => hits n ω * log n / n) atTop (𝓝 1))
    (hb : Tendsto (fun n => M (b n) ω / log n) atTop (𝓝 1)) :
    Tendsto (fun n => hits (n/2) ω * (M (b n) ω)⁻¹ * log n ^ 2 / n)
      atTop (𝓝 (1/2 : ℝ)) := by
  have h := (half_hits hp).div hb one_ne_zero
  rw [div_one] at h
  refine h.congr fun n => ?_
  simp only [Pi.div_apply, div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

lemma compensator_limit {ω : Ω}
    (hp : Tendsto (fun n => hits n ω * log n / n) atTop (𝓝 1))
    (hm : Tendsto (fun n => M n ω / log n) atTop (𝓝 1)) :
    Tendsto (fun n => compensator n ω * log n ^ 2 / n) atTop (𝓝 (1/2 : ℝ)) := by
  have hu : Tendsto (fun n : ℕ => M (n/2) ω / log n) atTop (𝓝 1) := by
    have h := (hm.comp half_top).mul half_log
    rw [one_mul] at h
    refine h.congr' ?_
    filter_upwards [(log_top.comp half_top).eventually_ne_atTop 0] with n hn
    simp only [Function.comp_apply] at *
    field_simp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (boundary_limit (b := id) hp hm) (boundary_limit (b := fun n => n/2) hp hu)
  · exact fun n => div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (compensator_bounds n ω).1 (sq_nonneg _)) (by positivity)
  · exact fun n => div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (compensator_bounds n ω).2 (sq_nonneg _)) (by positivity)

/-- Theorem 1. The limit is along all integers, with no parity restriction. -/
theorem goldbach_count : ∀ᵐ ω ∂law,
    Tendsto (fun N : ℕ => ((pairs ω N).card : ℝ) / ((N : ℝ) / (2 * log N ^ 2)))
      atTop (𝓝 1) := by
  filter_upwards [goldbach_deviation, prime_number, mertens] with ω hd hp hm
  have h := hd.add (compensator_limit hp hm)
  have hl := log_ratio (tendsto_add_atTop_nat 3) (shift_ratio 3) one_ne_zero
  have H := ((h.mul (hl.pow 2)).div (shift_ratio 3) one_ne_zero).const_mul 2
  norm_num at H
  rw [← tendsto_add_atTop_iff_nat 3]
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop 0, log_top.eventually_ne_atTop 0] with n hn hlog
  push_cast
  field_simp
  ring

/-- Almost surely, every sufficiently large integer is a sum of two distinct random primes. -/
theorem goldbach_all : ∀ᵐ ω ∂law, ∀ᶠ N : ℕ in atTop,
    ∃ p q, p < q ∧ p + q = N ∧ RandomPrime ω p ∧ RandomPrime ω q := by
  filter_upwards [goldbach_count] with ω h
  filter_upwards [h.eventually_const_lt zero_lt_one] with N hN
  have hpos : 0 < (pairs ω N).card := Nat.pos_of_ne_zero (fun he => by simp [he] at hN)
  obtain ⟨⟨p,q⟩, hp⟩ := card_pos.mp hpos
  exact ⟨p,q,mem_pairs.mp hp⟩

/-- Chance News 9.08, item 16 (2000). The threshold may depend on the realization. -/
theorem chance_news : ∀ᵐ ω ∂law, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    ∃ p q, RandomPrime ω p ∧ RandomPrime ω q ∧ p + q = N := by
  filter_upwards [goldbach_all] with ω h
  obtain ⟨N₀,hN⟩ := eventually_atTop.1 h
  refine ⟨N₀, fun N hn _ => ?_⟩
  obtain ⟨p,q,_,he,hp,hq⟩ := hN N hn
  exact ⟨p,q,hp,hq,he⟩

end Hawkins
