import QuaternionCore

noncomputable section
namespace MaximalNorm

lemma circle_power_separation (z : ℂ) (hz : ‖z‖ = 1) (hne : z ≠ 1) :
    ∃ n : ℕ, 1 ≤ ‖z^n-1‖ := by
  by_contra! h
  have hre (n : ℕ) : (1:ℝ)/2 ≤ (z^n).re := by
    have hu : ‖z^n‖=1 := by rw [norm_pow,hz,one_pow]
    have h1 := Complex.sq_norm (z^n)
    have h2 := Complex.sq_norm (z^n-1)
    rw [hu,Complex.normSq_apply] at h1
    rw [Complex.normSq_apply] at h2
    simp only [Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,sub_zero] at h2
    nlinarith [h n, norm_nonneg (z^n-1)]
  have hp : 0 < ‖z-1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨N,hN⟩ := exists_nat_gt (4 / ‖z-1‖)
  let S : ℂ := ∑ k ∈ Finset.range N, z^k
  have hSprod : S * (z-1) = z^N - 1 := geom_sum_mul z N
  have hSn : ‖S‖ * ‖z-1‖ ≤ 2 := by
    rw [← norm_mul, hSprod]
    have hNnorm : ‖z^N‖=1 := by rw [norm_pow,hz,one_pow]
    exact (norm_sub_le _ _).trans (by rw [hNnorm,norm_one]; norm_num)
  have hSr : (N:ℝ)/2 ≤ S.re := by
    dsimp [S]
    rw [Complex.re_sum]
    calc
      (N:ℝ)/2 = ∑ _ ∈ Finset.range N, (1:ℝ)/2 := by simp; ring
      _ ≤ _ := Finset.sum_le_sum (fun k _ => hre k)
  have hN' : 4 < (N:ℝ) * ‖z-1‖ := (div_lt_iff₀ hp).mp hN
  have hR := Complex.re_le_norm S
  nlinarith [mul_le_mul_of_nonneg_right (hSr.trans hR) hp.le]

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [NormOneClass B]

lemma idempotent_power_formula (b Q : B) (α β : ℂ)
    (hQ : Q*Q = Q) (hb : b = α • (1-Q) + β • Q) (n : ℕ) :
    b^n = α^n • (1-Q) + β^n • Q := by
  have hP : (1-Q)*(1-Q) = (1-Q) := by
    rw [sub_mul,mul_sub,mul_sub,hQ]
    noncomm_ring
  have hPQ : (1-Q)*Q = 0 := by rw [sub_mul,one_mul,hQ,sub_self]
  have hQP : Q*(1-Q) = 0 := by rw [mul_sub,mul_one,hQ,sub_self]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ b,ih,hb,pow_succ α,pow_succ β,add_mul,mul_add,mul_add]
    simp only [smul_mul_assoc,mul_smul_comm,hP,hQ,hPQ,hQP,smul_zero,add_zero,zero_add,smul_smul]
    rw [mul_comm α (α^n), mul_comm β (β^n)]

lemma two_root_bound (b Q : B) (α β : ℂ)
    (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1) (hne : α ≠ β)
    (hQ : Q*Q = Q) (hb : b = α • (1-Q) + β • Q)
    (hpow : ∀ n : ℕ, ‖b^n‖ ≤ 1) :
    ‖b-1‖ ≤ 5 * max ‖α-1‖ ‖β-1‖ := by
  have hαnz : α ≠ 0 := by intro h; simp [h] at hα
  let z : ℂ := α⁻¹ * β
  have hz : ‖z‖=1 := by simp [z,norm_mul,hα,hβ]
  have hzne : z ≠ 1 := by
    intro h
    apply hne
    dsimp [z] at h
    calc
      α = α * 1 := by simp
      _ = α * (α⁻¹ * β) := by rw [h]
      _ = β := by rw [← mul_assoc,mul_inv_cancel₀ hαnz,one_mul]
  obtain ⟨n,hn⟩ := circle_power_separation z hz hzne
  have hp := idempotent_power_formula b Q α β hQ hb n
  have heq : (α⁻¹)^n • b^n - 1 = (z^n-1) • Q := by
    rw [hp,smul_add,smul_smul,smul_smul,← mul_pow,inv_mul_cancel₀ hαnz,one_pow,one_smul,← mul_pow]
    change 1-Q+z^n • Q-1 = (z^n-1) • Q
    rw [sub_smul,one_smul]
    abel
  have hQnorm : ‖Q‖ ≤ 2 := by
    have hhh : ‖(α⁻¹)^n • b^n - 1‖ ≤ 2 := by
      have hh := norm_sub_le ((α⁻¹)^n • b^n) (1:B)
      rw [norm_smul,norm_pow,norm_inv,hα,inv_one,one_pow,one_mul,norm_one] at hh
      linarith [hpow n]
    rw [heq,norm_smul] at hhh
    nlinarith [mul_le_mul_of_nonneg_right hn (norm_nonneg Q)]
  have he : b-1 = (α-1) • (1:B) + (β-α) • Q := by
    rw [hb,smul_sub,sub_smul,one_smul,sub_smul]
    abel
  rw [he]
  have hh := norm_add_le ((α-1) • (1:B)) ((β-α) • Q)
  rw [norm_smul,norm_smul,norm_one,mul_one] at hh
  have hd : ‖β-α‖ ≤ 2 * max ‖α-1‖ ‖β-1‖ := by
    calc
      ‖β-α‖ = ‖(β-1)-(α-1)‖ := by ring_nf
      _ ≤ ‖β-1‖ + ‖α-1‖ := norm_sub_le _ _
      _ ≤ 2 * max ‖α-1‖ ‖β-1‖ := by linarith [le_max_left ‖α-1‖ ‖β-1‖,le_max_right ‖α-1‖ ‖β-1‖]
  refine hh.trans ?_
  calc
    ‖α-1‖ + ‖β-α‖ * ‖Q‖ ≤ max ‖α-1‖ ‖β-1‖ + (2*max ‖α-1‖ ‖β-1‖)*2 :=
      add_le_add (le_max_left _ _) (mul_le_mul hd hQnorm (norm_nonneg _) (by positivity))
    _ = _ := by ring

open scoped Quaternion

/-- Two scalar spectral summands, with the singleton case treated separately,
are enough for the exact Lipschitz bound in Lemma 1. -/
theorem quaternion_root_bound (b : B) (q : ℍ) (hq : ‖q‖=1)
    (hpow : ∀ n : ℕ, ‖b^n‖ ≤ 1)
    (hdata :
      (rootPlus q = rootMinus q ∧ b = rootPlus q • (1:B)) ∨
      (rootPlus q ≠ rootMinus q ∧
        ∃ Q : B, Q*Q=Q ∧ b = rootPlus q • (1-Q) + rootMinus q • Q)) :
    ‖b-1‖ ≤ 5 * ‖q-1‖ := by
  rcases hdata with ⟨_,hb⟩|⟨hne,Q,hQ,hb⟩
  · have he : b-1 = (rootPlus q-1) • (1:B) := by rw [sub_smul,one_smul,hb]
    rw [he,norm_smul,norm_one,mul_one,(root_distance q).1]
    linarith [norm_nonneg (q-1)]
  · have hh := two_root_bound b Q _ _ (root_unit q hq).1 (root_unit q hq).2 hne hQ hb hpow
    simpa [(root_distance q).1,(root_distance q).2] using hh

end MaximalNorm

