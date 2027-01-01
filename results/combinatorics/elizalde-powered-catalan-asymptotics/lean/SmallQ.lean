import Product
open Filter Topology Finset
namespace PoweredCatalan
lemma Q_small (hp : ∀ n, 0 < Q n 1)
    (hg : ∀ R : ℕ, Tendsto (fun n => (R:ℝ)^n/Q n 1) atTop (𝓝 0)) :
    Tendsto (fun n => Q n 0 / Q n 1) atTop (𝓝 0) := by
  let A (n k : ℕ) := (P n (0+k):ℝ)/(k.factorial:ℝ)
  have ap (n k : ℕ) : 0 ≤ A n k := by unfold A; positivity
  have sm (k : ℕ) : Tendsto (fun n => A n k / Q n 1) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (hg (k^2)) (Eventually.of_forall fun n => div_nonneg (ap n k) (hp n).le) ?_
    filter_upwards with n
    apply div_le_div_of_nonneg_right _ (hp n).le
    unfold A
    refine (div_le_self (by positivity) (show (1:ℝ) ≤ k.factorial by exact_mod_cast Nat.factorial_pos k)).trans ?_
    rw [zero_add]
    exact_mod_cast (show P n k ≤ (k^2)^n by rw [←pow_mul]; exact P_bound n k)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun n => ha.trans_le (div_nonneg (Q_nonneg n 0) (hp n).le)
  intro ε he
  obtain ⟨N,hN⟩ := exists_nat_gt (2/ε)
  have L : Tendsto (fun n => ∑ k ∈ range N, A n k / Q n 1) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (range N) (fun k _ => sm k)
  filter_upwards [L.eventually_lt_const (half_pos he)] with n hn
  have hs : HasSum (A n) (Q n 0) := (summable_P n 0).hasSum
  have hw : HasSum (fun k : ℕ => (k:ℝ)*A n k) (Q n 1) := by
    rw [←Q_shift n 0]
    exact (weighted_summable n 0).hasSum
  have H : Q n 0 - ∑ k ∈ range N, A n k ≤ ε/2*Q n 1 := by
    refine (hasSum_le ?_ ((hasSum_nat_add_iff' N).mpr hs)
      (((hasSum_nat_add_iff' N).mpr hw).mul_left (ε/2))).trans ?_
    · intro k
      have hk : 2/ε < ((k+N:ℕ):ℝ) := hN.trans_le (Nat.cast_le.mpr (Nat.le_add_left N k))
      have hh := (div_lt_iff₀ he).mp hk
      change A n (k+N) ≤ ε/2 * (((k+N:ℕ):ℝ) * A n (k+N))
      rw [← mul_assoc]
      exact le_mul_of_one_le_left (ap _ _) (by linarith)
    · apply mul_le_mul_of_nonneg_left _ (half_pos he).le
      exact sub_le_self _ (Finset.sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (ap n k))
  change (∑ k ∈ range N, A n k / Q n 1) < ε/2 at hn
  simp only [div_eq_mul_inv,←Finset.sum_mul] at hn
  rw [←div_eq_mul_inv,div_lt_iff₀ (hp n)] at hn
  rw [div_lt_iff₀ (hp n)]
  linarith
end PoweredCatalan
