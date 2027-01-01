import Radical
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace Erd980

open Finset
open scoped BigOperators

def primeProduct {j : ℕ} (q : Fin j → ℕ) (u : Fin j → ℕ) : ℚ :=
  ∏ i : Fin j, (q i : ℚ) ^ u i

lemma primeProduct_pos {j : ℕ} {q : Fin j → ℕ} (hq : ∀ i, (q i).Prime) (u : Fin j → ℕ) :
    0 < primeProduct q u := Finset.prod_pos (fun i _ => pow_pos (by exact_mod_cast (hq i).pos) _)

lemma padicValRat_prod {ι : Type*} (p : ℕ) [Fact p.Prime] (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, f i ≠ 0) : padicValRat p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValRat p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, padicValRat.mul (hf a (mem_insert_self _ _))
      (Finset.prod_ne_zero_iff.mpr (fun i hi => hf i (mem_insert_of_mem hi))), ih]
    exact fun i hi => hf i (mem_insert_of_mem hi)

lemma primeProduct_valuation {j : ℕ} {q : Fin j → ℕ} (hq : ∀ i, (q i).Prime)
    (hinj : Function.Injective q) (u : Fin j → ℕ) (i : Fin j) :
    padicValRat (q i) (primeProduct q u) = (u i : ℤ) := by
  classical
  letI : Fact (q i).Prime := ⟨hq i⟩
  unfold primeProduct
  rw [padicValRat_prod]
  · simp only [padicValRat.pow]
    rw [Finset.sum_eq_single i]
    · rw [padicValRat.self (hq i).one_lt, mul_one]
    · intro l _ hl
      have hdvd : ¬q i ∣ q l := by
        intro h
        have he := ((hq l).dvd_iff_eq (hq i).ne_one).mp h
        exact hl (hinj he)
      rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hdvd, Int.natCast_zero, mul_zero]
    · simp
  · intro l _
    exact pow_ne_zero _ (by exact_mod_cast (hq l).ne_zero)

/-- Exact divisibility of each selected exponent whenever its prime product is a rational power. -/
lemma rational_power_exponents {j : ℕ} {q : Fin j → ℕ} (hq : ∀ i, (q i).Prime)
    (hinj : Function.Injective q) {u : Fin j → ℕ} {t : ℚ} {d : ℕ}
    (h : t^d = primeProduct q u) (i : Fin j) : ∃ v : ℤ, (u i : ℤ) = d*v := by
  letI : Fact (q i).Prime := ⟨hq i⟩
  refine ⟨padicValRat (q i) t, ?_⟩
  have he := congrArg (padicValRat (q i)) h
  rw [padicValRat.pow, primeProduct_valuation hq hinj] at he
  exact he.symm

lemma multiple_under_bound {u d : ℕ} (hu : u < d) {v : ℤ} (he : (u:ℤ) = d*v) : u=0 := by
  have hd : (0:ℤ) < d := by exact_mod_cast (show 0<d by omega)
  have h0 : (0:ℤ) ≤ u := by positivity
  have hu' : (u:ℤ)<d := by exact_mod_cast hu
  by_cases hv : v=0
  · simp [hv] at he; exact_mod_cast he
  · rcases lt_or_gt_of_ne hv with hneg|hpos
    · nlinarith [mul_neg_of_pos_of_neg hd hneg]
    · have h1 : (1:ℤ) ≤ v := by omega
      nlinarith [mul_le_mul_of_nonneg_left h1 hd.le]

lemma multiple_under_double {u e : ℕ} (hu : u < 2*e) {v : ℤ} (he : (u:ℤ) = e*v) :
    u=0 ∨ u=e := by
  have hd : (0:ℤ) < e := by exact_mod_cast (show 0<e by omega)
  have h0 : (0:ℤ) ≤ u := by positivity
  have hu' : (u:ℤ)<2*e := by exact_mod_cast hu
  have hv0 : 0 ≤ v := by
    by_contra! h
    nlinarith [mul_neg_of_pos_of_neg hd h]
  have hv2 : v < 2 := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left h hd.le]
  have hv : v=0 ∨ v=1 := by omega
  rcases hv with hv|hv
  · left; simp [hv] at he; exact_mod_cast he
  · right; simp [hv] at he; exact_mod_cast he

lemma primeProduct_mul_exponent {j e : ℕ} (q : Fin j → ℕ) (u : Fin j → ℕ) :
    primeProduct q (fun i => e*u i) = (primeProduct q u)^e := by
  unfold primeProduct
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  change (q i : ℚ) ^ (e*u i) = ((q i : ℚ)^u i)^e
  rw [mul_comm e, pow_mul]

end Erd980
