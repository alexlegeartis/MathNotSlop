import ErdosHall.Mean
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
An elementary estimate for the prime weights. The scaled logarithm w is chosen
so that the sum of w(p)/p on a band differs from its length by at most two.
-/

open Finset Filter Topology Real
noncomputable section
namespace ErdosHall

def primes (N : ℕ) := (Icc 0 N).filter Nat.Prime
@[simp] lemma mem_primes {N p : ℕ} : p ∈ primes N ↔ p.Prime ∧ p ≤ N := by
  simp [primes, and_comm]

lemma log_fact (N : ℕ) :
    log (N.factorial : ℝ) = ∑ p ∈ primes N, (N.factorial.factorization p : ℝ) * log p := by
  have hh : N.factorial.primeFactors = primes N := by
    ext p
    simp only [Nat.mem_primeFactors, mem_primes, Nat.factorial_ne_zero, ne_eq,
      not_false_eq_true, and_true]
    by_cases hp : p.Prime
    · simp [hp,hp.dvd_factorial]
    simp [hp]
  have h := Nat.prod_factorization_pow_eq_self N.factorial_ne_zero
  rw [Nat.prod_factorization_eq_prod_primeFactors, hh] at h
  conv => lhs; arg 1; arg 1; rw [← h]
  rw [Nat.cast_prod, log_prod]
  · simp [log_pow]
  intro p hp
  have := (mem_primes.mp hp).1.pos
  positivity

lemma prime_error {p : ℕ} (hp : p.Prime) :
    log p / ((p:ℝ) - 1) ≤ log p / p + 4 * (p:ℝ)^((-3/2):ℝ) := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h0 : (0:ℝ) < p := by linarith
  have h1 : 0 < (p:ℝ)-1 := by linarith
  rw [show (-3/2:ℝ) = 1/2 - 2 by norm_num, Real.rpow_sub h0, rpow_two]
  have hh := log_le_rpow_div h0.le (by norm_num : (0:ℝ)<1/2)
  have hn : 0 ≤ (p:ℝ)^((1/2):ℝ) := by positivity
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr h) hn]

lemma mertens :
    ∃ C : ℝ, 3 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      |(∑ p ∈ primes N, log p / (p:ℝ)) - log N| ≤ C := by
  let f (n : ℕ) := (n:ℝ)^((-3/2):ℝ)
  have hf : Summable f := Real.summable_nat_rpow.mpr (by norm_num)
  have hf0 (i : ℕ) : 0 ≤ f i := by unfold f; positivity
  have hsum : 0 ≤ ∑' n, f n := tsum_nonneg hf0
  refine ⟨3 + 4 * ∑' n, f n, by linarith, ?_⟩
  intro N hN
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0:ℝ) < N := by linarith
  have hN' : N ≠ 0 := by omega
  apply abs_le.mpr
  constructor
  · have lower : (N:ℝ) * log N - N ≤ log (N.factorial:ℝ) := by
      have hh : 0 ≤ log (2 * π) := log_nonneg (by linarith [pi_gt_three])
      linarith [Stirling.le_log_factorial_stirling hN',log_nonneg hN1]
    have upper : log (N.factorial:ℝ) ≤ (N:ℝ) *
        (∑ p ∈ primes N, (log p / (p:ℝ) + 4 * f p)) := by
      rw [log_fact, mul_sum]
      apply sum_le_sum
      intro p hp
      have hp' := (mem_primes.mp hp).1
      have h : (2:ℝ) ≤ p := by exact_mod_cast hp'.two_le
      have he : (N.factorial.factorization p:ℝ) ≤ (N:ℝ) / (p-1:ℝ) := by
        rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hp'.one_lt.le]
        exact (Nat.cast_le.mpr (Nat.factorization_factorial_le_div_pred hp' N)).trans
          Nat.cast_div_le
      apply le_trans (mul_le_mul_of_nonneg_right he (log_nonneg (by linarith)))
      rw [div_mul_eq_mul_div, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (prime_error hp') hN0.le
    rw [sum_add_distrib, ← mul_sum] at upper
    have hh := (mul_le_mul_iff_right₀ hN0).mp
      (show (N:ℝ) * (log N - 1) ≤ N * ((∑ p ∈ primes N, log p / (p:ℝ)) + 4 * ∑ i ∈ primes N, f i) by rw [mul_sub, mul_one]; exact lower.trans upper)
    linarith [hf.sum_le_tsum (primes N) (fun n _ => hf0 n)]
  · have upper : log (N.factorial:ℝ) ≤ (N:ℝ) * log N := by
      simpa only [log_pow] using log_le_log (by positivity : (0:ℝ)<N.factorial)
        (show (N.factorial:ℝ) ≤ (N:ℝ) ^ N by exact_mod_cast N.factorial_le_pow)
    have lower : (N:ℝ) * (∑ p ∈ primes N, log p / (p:ℝ)) ≤
        log (N.factorial:ℝ) + ∑ p ∈ primes N, log p := by
      rw [log_fact, ← sum_add_distrib, mul_sum]
      apply sum_le_sum
      intro p hp
      obtain ⟨h,hpN⟩ := mem_primes.mp hp
      have hd : N / p ≤ N.factorial.factorization p := by
        rw [Nat.factorization_factorial h (Nat.lt_add_one (Nat.log p N))]
        have hl : 1 ≤ Nat.log p N := Nat.le_log_of_pow_le h.one_lt (by simpa)
        simpa using single_le_sum (f := fun i => N / p ^ i) (fun _ _ => Nat.zero_le _)
          (mem_Ico.mpr ⟨le_refl 1, Nat.lt_succ_of_le hl⟩)
      have he : (N:ℝ) / p ≤ (N.factorial.factorization p:ℝ) + 1 := by
        apply (div_le_iff₀ (by exact_mod_cast h.pos : (0:ℝ)<p)).mpr
        rw [mul_comm]
        exact_mod_cast (Nat.lt_mul_div_succ N h.pos).le.trans (Nat.mul_le_mul_left p
          (Nat.succ_le_succ hd))
      rw [← add_one_mul, ← mul_div_assoc, ← div_mul_eq_mul_div]
      exact mul_le_mul_of_nonneg_right he (log_nonneg (by exact_mod_cast h.one_lt.le))
    have ht := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg (α := ℝ) N)
    rw [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast] at ht
    change (∑ p ∈ primes N, log p) ≤ _ at ht
    have hb := (mul_le_mul_iff_right₀ hN0).mp
      (show (N:ℝ) * (∑ p ∈ primes N, log p / (p:ℝ)) ≤ N * (log N + log 4) by
        rw [mul_add, mul_comm (N:ℝ) (log 4)]
        exact lower.trans (add_le_add upper ht))
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]

structure Scale where
  c : ℝ
  big : 1 ≤ c
  est : ∀ x : ℝ, 0 ≤ x →
    |(∑ p ∈ primes ⌊exp (c*x)⌋₊, log p / (p:ℝ)) / c - x| ≤ 1

lemma scale_exists : Nonempty Scale := by
  obtain ⟨C,hC,h⟩ := mertens
  refine ⟨C+1,by linarith,?_⟩
  intro x hx
  let y := exp ((C+1)*x)
  let N := ⌊y⌋₊
  have hy : 1 ≤ y := Real.one_le_exp (by nlinarith)
  have hn : 1 ≤ N := Nat.le_floor (by simpa)
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hN : (0:ℝ) < N := by linarith
  have hlo : log N ≤ (C+1)*x := by
    exact (log_le_iff_le_exp hN).mpr (Nat.floor_le (by linarith : 0 ≤ y))
  have hhi : (C+1)*x ≤ log N + 1 := by
    have hb : y ≤ 2*N := by linarith [show y < (N:ℝ)+1 from Nat.lt_floor_add_one y]
    have he := log_le_log (by linarith : 0 < y) hb
    rw [log_mul (by norm_num) hN.ne'] at he
    unfold y at he
    rw [log_exp] at he
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have ha := abs_le.mp (h N hn)
  change |(∑ p ∈ primes N, log p / (p:ℝ)) / (C+1) - x| ≤ 1
  have h0 : 0 < C + 1 := by linarith
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ h0, div_le_iff₀ h0]
  constructor <;> linarith

namespace Scale
variable (d : Scale)
def w (p : ℕ) := log p / d.c
def band (a b : ℝ) := primes ⌊exp (d.c*b)⌋₊ \ primes ⌊exp (d.c*a)⌋₊
def W (s : PS) := ∑ p ∈ s, d.w p
def mass (s : PS) := ∑ p ∈ s, 1 / (p:ℝ)

lemma pos : 0 < d.c := by linarith [d.big]

lemma mem_band {a b : ℝ} {p : ℕ} :
    p ∈ d.band a b ↔ p.Prime ∧ a < d.w p ∧ d.w p ≤ b := by
  unfold band
  rw [Finset.mem_sdiff, mem_primes, mem_primes, Nat.le_floor_iff (exp_pos _).le,
    Nat.le_floor_iff (exp_pos _).le]
  by_cases hp : p.Prime
  · have h0 : (0:ℝ) < p := by exact_mod_cast hp.pos
    simp [hp,w,← log_le_iff_le_exp h0, div_le_iff₀ d.pos, lt_div_iff₀ d.pos,
      mul_comm d.c, and_comm]
  simp [hp]

lemma pr_band (a b : ℝ) : Pr (d.band a b) := fun _ hp => (d.mem_band.mp hp).1

lemma band_est {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) :
    |(∑ p ∈ d.band a b, d.w p / (p:ℝ)) - (b-a)| ≤ 2 := by
  have sub : primes ⌊exp (d.c*a)⌋₊ ⊆ primes ⌊exp (d.c*b)⌋₊ := by
    intro p hp
    simp only [mem_primes] at *
    exact ⟨hp.1,hp.2.trans (Nat.floor_mono (exp_le_exp.mpr (by gcongr; exact d.pos.le)))⟩
  have he : (∑ p ∈ d.band a b, d.w p / (p:ℝ)) =
      (∑ p ∈ primes ⌊exp (d.c*b)⌋₊, log p / (p:ℝ)) / d.c -
      (∑ p ∈ primes ⌊exp (d.c*a)⌋₊, log p / (p:ℝ)) / d.c := by
    rw [← sub_div, ← sum_sdiff sub, add_sub_cancel_right, sum_div]
    exact sum_congr rfl (fun p _ => div_right_comm ..)
  rw [he, abs_le]
  constructor <;> linarith [abs_le.mp (d.est a ha),abs_le.mp (d.est b (ha.trans hb))]

lemma mass_ge {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) : b-a-2 ≤ b * mass (d.band a b) := by
  apply le_trans (b := ∑ p ∈ d.band a b, d.w p / (p:ℝ))
  · linarith [abs_le.mp (d.band_est ha hb)]
  unfold mass
  rw [mul_sum]
  exact sum_le_sum fun p hp => by
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (d.mem_band.mp hp).2.2 (by positivity)

lemma mass_le {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) : a * mass (d.band a b) ≤ b-a+2 := by
  apply le_trans (b := ∑ p ∈ d.band a b, d.w p / (p:ℝ))
  · unfold mass
    rw [mul_sum]
    exact sum_le_sum fun p hp => by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (d.mem_band.mp hp).2.1.le (by positivity)
  linarith [abs_le.mp (d.band_est ha hb)]

end Scale
end ErdosHall
