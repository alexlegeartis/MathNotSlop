import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open Finset
namespace LucasDensity

def lucas (P Q : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n+2 => P * lucas P Q (n+1) - Q * lucas P Q n

def Regular (P Q : ℤ) : Prop :=
  P ≠ 0 ∧ Q ≠ 0 ∧ Nat.Coprime P.natAbs Q.natAbs ∧ P^2 - 4*Q ≠ 0 ∧
  ∀ n : ℕ, 0 < n → lucas P Q n ≠ 0

def factU (U : ℕ → ℤ) (n : ℕ) : ℚ := ∏ i ∈ range n, (U (i+1) : ℚ)
def multi (U : ℕ → ℤ) (l n : ℕ) : ℚ := factU U ((l+1)*n) / factU U n ^ (l+1)
def catalan (U : ℕ → ℤ) (l n : ℕ) : ℚ := multi U l n / (U (n+1) : ℚ)^l

def Integral (z : ℚ) : Prop := ∃ a : ℤ, (a : ℚ) = z
theorem fact_ne {U : ℕ → ℤ} (h : ∀ n, 0 < n → U n ≠ 0) (n : ℕ) :
    factU U n ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro i hi
  exact_mod_cast h (i+1) (by omega)
theorem multi_ne {U : ℕ → ℤ} (h : ∀ n, 0 < n → U n ≠ 0) (l n : ℕ) :
    multi U l n ≠ 0 := div_ne_zero (fact_ne h _) (pow_ne_zero _ (fact_ne h _))
theorem catalan_ne {U : ℕ → ℤ} (h : ∀ n, 0 < n → U n ≠ 0) (l n : ℕ) :
    catalan U l n ≠ 0 := by
  apply div_ne_zero (multi_ne h l n)
  apply pow_ne_zero
  exact_mod_cast h (n+1) (by omega)

-- Prop. 13.2--3 in the primary source (omitting the explicit formula for δ).
structure RankData (U : ℕ → ℤ) (p : ℕ) where
  rho : ℕ
  two : 2 ≤ rho
  delta : ℕ
  hit : ∀ n, 0 < n → ((p : ℤ) ∣ U n ↔ rho ∣ n)
  valuation : ∀ t, 0 < t →
    padicValInt p (U (rho*t)) =
      padicValInt p (U rho) + padicValNat p t + (if p ∣ t then delta else 0)

def RankSource : Prop :=
  ∀ P Q : ℤ, Regular P Q → ∀ p : ℕ, p.Prime →
    ((p : ℤ) ∣ Q → ∀ n, 0 < n → ¬ (p : ℤ) ∣ lucas P Q n) ∧
    (¬ (p : ℤ) ∣ Q → Nonempty (RankData (lucas P Q) p))

theorem integer_of_nonnegative {z : ℚ} (_hz : z ≠ 0)
    (h : ∀ p : ℕ, p.Prime → 0 ≤ padicValRat p z) : Integral z := by
  by_cases hd : z.den = 1
  · exact ⟨z.num, Rat.coe_int_num_of_den_eq_one hd⟩
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hd
  letI : Fact p.Prime := ⟨hp⟩
  have hn : ¬ p ∣ z.num.natAbs := by
    intro hpn
    have hg : p ∣ Nat.gcd z.num.natAbs z.den := Nat.dvd_gcd hpn hpd
    rw [z.reduced.gcd_eq_one] at hg
    exact hp.not_dvd_one hg
  have hv : padicValInt p z.num = 0 := padicValNat.eq_zero_of_not_dvd hn
  have hdv := one_le_padicValNat_of_dvd z.den_ne_zero hpd
  have hpv := h p hp
  rw [padicValRat_def, hv] at hpv
  omega

theorem fact_valuation {U : ℕ → ℤ} (h : ∀ n, 0 < n → U n ≠ 0)
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    padicValRat p (factU U n) = ∑ i ∈ range n, (padicValInt p (U (i+1)) : ℤ) := by
  induction n with
  | zero => simp [factU]
  | succ n ih =>
    rw [factU, prod_range_succ]
    change padicValRat p (factU U n * (U (n+1) : ℚ)) = _
    have hu : (U (n+1) : ℚ) ≠ 0 := by exact_mod_cast h (n+1) (by omega)
    rw [padicValRat.mul (fact_ne h n) hu, ih, sum_range_succ, padicValRat.of_int]

theorem val_cat {U : ℕ → ℤ} (h : ∀ n, 0 < n → U n ≠ 0)
    (p : ℕ) [Fact p.Prime] (l n : ℕ) :
    padicValRat p (catalan U l n) =
      padicValRat p (multi U l n) - (l : ℤ) * padicValInt p (U (n+1)) := by
  rw [catalan, padicValRat.div (multi_ne h l n) (pow_ne_zero _ (by exact_mod_cast h (n+1) (by omega))),
    padicValRat.pow, padicValRat.of_int]

theorem val_multi {U : ℕ → ℤ} (h : ∀ n, 0 < n → U n ≠ 0)
    (p : ℕ) [Fact p.Prime] (l n : ℕ) :
    padicValRat p (multi U l n) =
      padicValRat p (factU U ((l+1)*n)) - (l+1 : ℤ) * padicValRat p (factU U n) := by
  rw [multi, padicValRat.div (fact_ne h _) (pow_ne_zero _ (fact_ne h _)),
    padicValRat.pow, Nat.cast_add, Nat.cast_one]

theorem val_no_rank {U : ℕ → ℤ} (h : ∀ n, 0 < n → U n ≠ 0)
    (p : ℕ) [Fact p.Prime] (hno : ∀ n, 0 < n → ¬ (p : ℤ) ∣ U n) (l n : ℕ) :
    padicValRat p (catalan U l n) = 0 := by
  rw [val_cat h, val_multi h, fact_valuation h, fact_valuation h, padicValInt.eq_zero_of_not_dvd (hno _ (by omega))]
  simp [padicValInt.eq_zero_of_not_dvd (hno _ (Nat.succ_pos _))]
end LucasDensity
