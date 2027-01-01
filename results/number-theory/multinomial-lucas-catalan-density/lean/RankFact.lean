import Core
open Finset
namespace LucasDensity

def A {U : ℕ → ℤ} {p : ℕ} (D : RankData U p) := padicValInt p (U D.rho)

theorem val_rank {U : ℕ → ℤ} {p : ℕ} (D : RankData U p) (n : ℕ) (hn : 0 < n) :
    padicValInt p (U n) =
      if D.rho ∣ n then A D + padicValNat p (n/D.rho) +
         (if p ∣ n/D.rho then D.delta else 0) else 0 := by
  by_cases hd : D.rho ∣ n
  · rw [if_pos hd]
    have hq : 0 < n / D.rho := Nat.div_pos (Nat.le_of_dvd hn hd) (by have := D.two; omega)
    simpa [A, Nat.mul_div_cancel' hd] using D.valuation (n / D.rho) hq
  · rw [if_neg hd]
    exact padicValInt.eq_zero_of_not_dvd (mt ((D.hit n hn).mp) hd)

theorem rankFact {U : ℕ → ℤ} (h : ∀ n, 0 < n → U n ≠ 0)
    (p : ℕ) [Fact p.Prime] (D : RankData U p) (n : ℕ) :
    padicValRat p (factU U n) =
      ((A D * (n/D.rho) + padicValNat p (n/D.rho).factorial + D.delta * (n/(D.rho*p)) : ℕ) : ℤ) := by
  rw [fact_valuation h]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, val_rank D _ (by omega)]
    by_cases hd : D.rho ∣ n+1
    · have hq := Nat.succ_div_of_dvd hd
      have he := Nat.dvd_div_iff_mul_dvd (a:=p) hd
      by_cases ht : p ∣ (n+1)/D.rho
      · have hd2 := he.mp ht
        rw [if_pos hd, if_pos ht, hq, Nat.factorial_succ,
          padicValNat.mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _),
          Nat.succ_div_of_dvd hd2]
        push_cast
        ring
      · have hd2 := mt he.mpr ht
        rw [if_pos hd, if_neg ht, hq, Nat.factorial_succ,
          padicValNat.mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _),
          Nat.succ_div_of_not_dvd hd2]
        push_cast
        ring
    · have hd' : ¬ D.rho*p ∣ n+1 := fun h' => hd ((dvd_mul_right D.rho p).trans h')
      rw [if_neg hd, Nat.succ_div_of_not_dvd hd, Nat.succ_div_of_not_dvd hd']
      simp

-- A common finite cutoff expresses all three contributions as nonnegative floor differences.
def floorDiff (l r n : ℕ) : ℤ :=
  (((l+1)*n/r : ℕ) : ℤ) - (l+1 : ℤ)*(n/r : ℕ)

theorem floorDiff_eq (l r n : ℕ) (hr : 0 < r) :
    floorDiff l r n = (((l+1)*(n%r)/r : ℕ) : ℤ) := by
  unfold floorDiff
  have hn := Nat.mod_add_div n r
  have hx : (l+1)*n = r*((l+1)*(n/r)) + (l+1)*(n%r) := by
    conv_lhs => rw [← hn]
    ring
  rw [hx, Nat.mul_add_div hr]
  push_cast
  ring

theorem floorDiff_nonneg (l r n : ℕ) (hr : 0 < r) :
    0 ≤ floorDiff l r n := by rw [floorDiff_eq l r n hr]; positivity

theorem floorDiff_one (l r n : ℕ) (hl : 0 < l) (hr : 0 < r) (hh : r ≤ 2*(n%r)) :
    1 ≤ floorDiff l r n := by
  rw [floorDiff_eq l r n hr]
  have h : 1 ≤ ((l+1)*(n%r))/r := (Nat.le_div_iff_mul_le hr).2 (by nlinarith)
  exact_mod_cast h

theorem val_formula {U : ℕ → ℤ} (h : ∀ n, 0 < n → U n ≠ 0)
    (p : ℕ) [Fact p.Prime] (D : RankData U p) (l n b : ℕ)
    (hb : Nat.log p (((l+1)*n)/D.rho) < b) :
    padicValRat p (multi U l n) =
      (A D : ℤ) * floorDiff l D.rho n +
      (∑ j ∈ Ico 1 b, floorDiff l (D.rho*p^j) n) +
      (D.delta : ℤ) * floorDiff l (D.rho*p) n := by
  have hb' : Nat.log p (n/D.rho) < b := lt_of_le_of_lt (Nat.log_mono_right
    (Nat.div_le_div_right (by nlinarith : n ≤ (l+1)*n))) hb
  rw [val_multi h, rankFact h p D, rankFact h p D, padicValNat_factorial hb, padicValNat_factorial hb']
  simp only [Nat.div_div_eq_div_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sum]
  simp only [floorDiff, sum_sub_distrib, ← mul_sum]
  ring

end LucasDensity
