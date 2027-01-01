import RankFact
import Digits
open Finset
namespace LucasDensity

theorem digits_floor (p rho l n j : ℕ) (hp : 0 < p) (hr : 0 < rho) (hl : 0 < l) :
    (high p ((n/rho)/p^j) : ℤ) ≤ floorDiff l (rho*p^(j+1)) n := by
  let r := rho*p^j
  have hr' : 0 < r := by dsimp [r]; positivity
  have he : rho*p^(j+1) = r*p := by rw [pow_succ]; dsimp [r]; ring
  rw [he,high]
  split_ifs with h
  · have hh : p ≤ 2*(n/r%p) := by
      dsimp [r]
      rw [← Nat.div_div_eq_div_mul]
      omega
    have hm := Nat.div_mul_le_self (n%(r*p)) r
    rw [Nat.mod_mul_right_div_self] at hm
    have hs := Nat.mul_le_mul_left r hh
    have ht : r*p ≤ 2*(n%(r*p)) := by nlinarith
    simpa using floorDiff_one l (r*p) n hl (by positivity) ht
  · simpa using floorDiff_nonneg l (r*p) n (by positivity)

theorem val_digit {U : ℕ → ℤ} (h : ∀ n, 0 < n → U n ≠ 0)
    (p : ℕ) [Fact p.Prime] (D : RankData U p) (l n m : ℕ) (hl : 0 < l) :
    (H p m (n/D.rho) : ℤ) ≤ padicValRat p (multi U l n) := by
  let b := max (m+1) (Nat.log p (((l+1)*n)/D.rho)+1)
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hr : 0 < D.rho := by have := D.two; omega
  have hb : Nat.log p (((l+1)*n)/D.rho) < b := (Nat.lt_succ_self _).trans_le (le_max_right _ _)
  have hm : m+1 ≤ b := le_max_left _ _
  rw [val_formula h p D l n b hb, H_sum, Nat.cast_sum]
  have h1 : (∑ j ∈ range m, (high p ((n/D.rho)/p^j) : ℤ)) ≤
      ∑ j ∈ range m, floorDiff l (D.rho*p^(j+1)) n :=
    sum_le_sum (fun j _ => digits_floor p D.rho l n j hp hr hl)
  have h2 : (∑ j ∈ range m, floorDiff l (D.rho*p^(j+1)) n) ≤
      ∑ j ∈ Ico 1 b, floorDiff l (D.rho*p^j) n := by
    rw [← show (∑ j ∈ Ico 1 (m+1), floorDiff l (D.rho*p^j) n) =
        ∑ j ∈ range m, floorDiff l (D.rho*p^(j+1)) n by
      rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel]; simp [Nat.add_comm]]
    apply sum_le_sum_of_subset_of_nonneg
    · intro j hj
      simp only [mem_Ico] at *
      omega
    · intro j _ _
      exact floorDiff_nonneg l _ n (by positivity)
  have h3 := floorDiff_nonneg l D.rho n hr
  have h4 := floorDiff_nonneg l (D.rho*p) n (mul_pos hr hp)
  have hA : 0 ≤ (A D : ℤ)*floorDiff l D.rho n := mul_nonneg (by positivity) h3
  have hδ : 0 ≤ (D.delta : ℤ)*floorDiff l (D.rho*p) n := mul_nonneg (by positivity) h4
  linarith

theorem floor_at_end (l r n : ℕ) (hl : 0 < l) (hr : l < r) (hd : r ∣ n+1) :
    floorDiff l r n = l := by
  have hr0 : 0 < r := by omega
  have hr1 : 1 < r := by omega
  have hm := Nat.dvd_iff_mod_eq_zero.mp hd
  rw [Nat.add_mod, Nat.mod_eq_of_lt hr1] at hm
  have hlt := Nat.mod_lt n hr0
  have hh : n%r+1 = r := by
    have hd' := Nat.dvd_iff_mod_eq_zero.mpr hm
    have hle := Nat.le_of_dvd (by omega : 0 < n%r+1) hd'
    omega
  rw [floorDiff_eq l r n hr0]
  have hlo : l ≤ (l+1)*(n%r)/r := (Nat.le_div_iff_mul_le hr0).2 (by nlinarith)
  have hhi : (l+1)*(n%r)/r < l+1 := (Nat.div_lt_iff_lt_mul hr0).2 (by nlinarith)
  have he : (l+1)*(n%r)/r = l := by omega
  rw [he]

theorem rank_cutoff {U : ℕ → ℤ} (h : ∀ n, 0 < n → U n ≠ 0)
    (p : ℕ) [Fact p.Prime] (D : RankData U p) (l n : ℕ) (hl : 0 < l)
    (hlarge : l < D.rho) :
    0 ≤ padicValRat p (catalan U l n) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hp1 : 1 ≤ p := by omega
  have hr : 0 < D.rho := by omega
  rw [val_cat h]
  by_cases hd : D.rho ∣ n+1
  · let t := (n+1)/D.rho
    let j0 := padicValNat p t
    let b := max (j0+1) (Nat.log p (((l+1)*n)/D.rho)+1)
    have ht : 0 < t := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hr
    have hb : Nat.log p (((l+1)*n)/D.rho) < b := (Nat.lt_succ_self _).trans_le (le_max_right _ _)
    have hj0 : j0+1 ≤ b := le_max_left _ _
    have hmul : D.rho*t = n+1 := Nat.mul_div_cancel' hd
    have hpow (j : ℕ) (hj : j ≤ j0) : D.rho*p^j ∣ n+1 := by
      rw [← hmul]
      exact Nat.mul_dvd_mul_left D.rho ((padicValNat_dvd_iff_le ht.ne').2 hj)
    have hlarge' (j : ℕ) : l < D.rho*p^j := by
      have hh := Nat.mul_le_mul_left D.rho (Nat.one_le_pow j p hp)
      omega
    have hs1 : (l : ℤ)*j0 ≤ ∑ j ∈ Ico 1 (j0+1), floorDiff l (D.rho*p^j) n := by
      calc
        _ = ∑ j ∈ Ico 1 (j0+1), (l : ℤ) := by
          simp [Nat.card_Ico, mul_comm]
        _ ≤ _ := sum_le_sum (fun j hj => le_of_eq (floor_at_end l _ n hl (hlarge' j)
          (hpow j (by have := mem_Ico.mp hj; omega))).symm)
    have hs2 : (∑ j ∈ Ico 1 (j0+1), floorDiff l (D.rho*p^j) n) ≤
        ∑ j ∈ Ico 1 b, floorDiff l (D.rho*p^j) n := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro j hj
        simp only [mem_Ico] at *
        omega
      · intro j _ _
        exact floorDiff_nonneg l _ n (by positivity)
    rw [val_formula h p D l n b hb, floor_at_end l D.rho n hl hlarge hd, val_rank D _ (by omega), if_pos hd]
    change 0 ≤ _ - (l : ℤ) * ((A D + j0 + (if p ∣ t then D.delta else 0) : ℕ) : ℤ)
    have hsum' := hs1.trans hs2
    by_cases hpt : p ∣ t
    · have hrt : D.rho*p ∣ n+1 := by rw [← hmul]; exact Nat.mul_dvd_mul_left D.rho hpt
      rw [if_pos hpt, floor_at_end l _ n hl (by simpa using hlarge' 1) hrt]
      push_cast
      nlinarith
    · rw [if_neg hpt]
      push_cast
      have hδ : 0 ≤ (D.delta : ℤ)*floorDiff l (D.rho*p) n :=
        mul_nonneg (by positivity) (floorDiff_nonneg l _ n (by positivity))
      nlinarith
  · rw [val_rank D _ (by omega), if_neg hd]
    have hv := val_digit h p D l n 0 hl
    simpa [H] using hv

theorem val_small_term {U : ℕ → ℤ} (p : ℕ) [Fact p.Prime]
    (D : RankData U p) (n k : ℕ) (hd : ¬ D.rho*p^k ∣ n+1) :
    padicValInt p (U (n+1)) ≤ A D + D.delta + k := by
  rw [val_rank D _ (by omega)]
  by_cases hh : D.rho ∣ n+1
  · rw [if_pos hh]
    have ht : 0 < (n+1)/D.rho := Nat.div_pos (Nat.le_of_dvd (by omega) hh) (by have := D.two; omega)
    have hq : ¬ p^k ∣ (n+1)/D.rho := mt (Nat.dvd_div_iff_mul_dvd hh).mp hd
    have hv := mt ((padicValNat_dvd_iff_le ht.ne').2) hq
    split_ifs <;> omega
  · rw [if_neg hh]; omega

end LucasDensity
