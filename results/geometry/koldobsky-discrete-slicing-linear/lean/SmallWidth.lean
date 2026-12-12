import ParityCount

open Set
namespace KoldobskySplit

lemma cube_le_four_pow (d : ℕ) (hd : 2 ≤ d) : (d : ℝ)^3 ≤ 4^d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    norm_num only [Nat.cast_succ, pow_succ]
    calc
      ((k : ℝ) + 1)^3 ≤ ((3/2 : ℝ) * k)^3 := by
        gcongr
        linarith
      _ = (27/8 : ℝ) * ((k : ℝ)^3) := by ring
      _ ≤ 4^k * 4 := by nlinarith [show 0 ≤ (4 : ℝ)^k by positivity]

theorem small_width_count {d : ℕ} (hd : 2 ≤ d) (K : Set (Fin d → ℝ))
    (hconv : Convex ℝ K) (hsym : ∀ x ∈ K, -x ∈ K)
    (v : (Fin d → ℤ) →ₗ[ℤ] ℤ) (w M : ℝ) (hw : 0 ≤ w) (hM : 4^d ≤ M)
    (hw2 : w^2 ≤ 64 * (d : ℝ)^5)
    (hdepth : ∀ x : Fin d → ℤ, liftZ x ∈ K → (v x : ℝ) ∈ Icc (-w/2) (w/2))
    [Finite {x : Fin d → ℤ // liftZ x ∈ K ∧ v x = 0}] :
    (latticeCount K : ℝ) ≤ 9 * d * M * (sectionCount v K : ℝ) := by
  let l := ⌈-w/2⌉
  let r := ⌊w/2⌋
  have hl : (-w/2) ≤ (l : ℝ) := Int.le_ceil _
  have hr : (r : ℝ) ≤ w/2 := Int.floor_le _
  have ht : ∀ x : Fin d → ℤ, liftZ x ∈ K → v x ∈ Finset.Icc l r := by
    intro x hx
    rw [Finset.mem_Icc]
    exact ⟨Int.ceil_le.mpr (hdepth x hx).1, Int.le_floor.mpr (hdepth x hx).2⟩
  have hcount := parity_level_count K hconv hsym v l r ht
  have hlen : ((Finset.Icc l r).card : ℝ) ≤ 1 + w := by
    rw [Int.card_Icc]
    by_cases h : 0 ≤ r + 1 - l
    · have hcast : ((r + 1 - l).toNat : ℝ) = (r : ℝ) + 1 - l := by
        exact_mod_cast Int.toNat_of_nonneg h
      rw [hcast]
      linarith
    · have hzero : (r + 1 - l).toNat = 0 := by omega
      simp [hzero]
      linarith
  have hdp : 0 ≤ (d : ℝ) := by positivity
  have hcube := cube_le_four_pow d hd
  have hfac : (64 : ℝ) * (d : ℝ)^5 ≤ (8 * d * 2^d)^2 := by
    calc
      (64 : ℝ) * (d : ℝ)^5 = (8 * (d : ℝ))^2 * (d : ℝ)^3 := by ring
      _ ≤ (8 * (d : ℝ))^2 * 4^d := mul_le_mul_of_nonneg_left hcube (by positivity)
      _ = (8 * (d : ℝ) * 2^d)^2 := by
        have hp : (4 : ℝ)^d = ((2 : ℝ)^d)^2 := by
          rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
        simp only [hp, mul_pow]
  have hwle : w ≤ 8 * d * 2^d := by
    have hnon : 0 ≤ (8 : ℝ) * d * 2^d := by positivity
    nlinarith [hw2.trans hfac, mul_nonneg hw hnon]
  have hone : (1 : ℝ) ≤ d * 2^d := by
    have ha : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    have hb : (1 : ℝ) ≤ 2^d := one_le_pow₀ (by norm_num)
    nlinarith
  have hcast :
      (latticeCount K : ℝ) ≤ ((Finset.Icc l r).card : ℝ) * 2^d *
        (sectionCount v K : ℝ) := by exact_mod_cast hcount
  calc
    (latticeCount K : ℝ) ≤ _ := hcast
    _ ≤ (1+w) * 2^d * (sectionCount v K : ℝ) := by gcongr
    _ ≤ (9 * d * 2^d) * 2^d * (sectionCount v K : ℝ) := by
      gcongr
      nlinarith
    _ = (9 * d * 4^d) * (sectionCount v K : ℝ) := by
      have hh : (2 : ℝ)^d * 2^d = 4^d := by rw [← mul_pow]; norm_num
      rw [mul_assoc (9 * (d:ℝ)), hh]
    _ ≤ _ := by gcongr

#print axioms small_width_count
end KoldobskySplit
