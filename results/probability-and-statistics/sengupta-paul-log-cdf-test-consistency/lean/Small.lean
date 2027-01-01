import Arrival
open Filter Finset Topology
namespace SP
lemma small_fresh {ω : Ω} {δ : ℝ} (hd : 0 < δ)
    (h : Tendsto (fun n : ℕ => gamma ω n / n) atTop (𝓝 1)) :
    ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, |gamma ω k - k| ≤ δ/2 * ((N:ℝ)+k) := by
  obtain ⟨K,hK⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp h (δ/2) (by positivity))
  let B := ∑ i ∈ range K, |gamma ω i - i|
  obtain ⟨M,hM⟩ := exists_nat_gt (B/(δ/2))
  filter_upwards [eventually_ge_atTop M] with N hN
  intro k
  by_cases hk : k < K
  · have hle : |gamma ω k - k| ≤ B :=
      single_le_sum (f:=fun i : ℕ => |gamma ω i - i|) (fun i _ => abs_nonneg _) (mem_range.mpr hk)
    have hh : (M:ℝ) ≤ N := by exact_mod_cast hN
    have hb := (div_lt_iff₀ (by positivity : 0 < δ/2)).mp hM
    nlinarith [mul_le_mul_of_nonneg_left hh hd.le, mul_nonneg hd.le (Nat.cast_nonneg (α:=ℝ) k)]
  · have t := hK k (by omega)
    rw [Real.dist_eq] at t
    have e : gamma ω k - k = (gamma ω k / k - 1) * k := by
      by_cases hz : k = 0
      · simp [hz,gamma]
      rw [sub_mul,div_mul_cancel₀ _ (by positivity),one_mul]
    rw [e,abs_mul,show |(k:ℝ)| = (k:ℝ) from abs_of_nonneg (Nat.cast_nonneg k)]
    nlinarith [mul_le_mul_of_nonneg_right t.le (Nat.cast_nonneg (α:=ℝ) k),
      mul_nonneg hd.le (Nat.cast_nonneg (α:=ℝ) N)]
lemma small_concat {ω : Ω} {δ : ℝ} (hd : 0 < δ) (N k : ℕ)
    (hp : ∀ i < N, |ω i - 1| ≤ δ/4)
    (ht : |gamma (fun i => ω (N+i)) k - k| ≤ δ/2 * ((N:ℝ)+k)) :
    |gamma ω (N+k) - ((N:ℝ)+k)| ≤ δ * ((N:ℝ)+k) := by
  have h : |gamma ω N - N| ≤ (N:ℝ)*(δ/4) := by
    have h' := (abs_sum_le_sum_abs (fun i => ω i - 1) (range N)).trans
      (sum_le_sum (fun i hi => hp i (mem_range.mp hi)))
    simpa [gamma,sum_sub_distrib] using h'
  have e : gamma ω (N+k) - ((N:ℝ)+k) =
      (gamma ω N - N) + (gamma (fun i => ω (N+i)) k - k) := by
    unfold gamma; rw [sum_range_add]; ring
  rw [e]
  apply (abs_add_le _ _).trans
  nlinarith [mul_nonneg hd.le (Nat.cast_nonneg (α:=ℝ) N),mul_nonneg hd.le (Nat.cast_nonneg (α:=ℝ) k)]
end SP
