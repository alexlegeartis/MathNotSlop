import Sandwich
import Mathlib.NumberTheory.PrimeCounting

open scoped BigOperators
namespace BalancedPrimeMass

theorem primeRangeCount_eq (z n : ℕ) (h : z ≤ n) :
    primeRangeCount z n = Nat.primeCounting n - Nat.primeCounting z := by
  have he : (Finset.Icc 1 n).filter (fun p => Nat.Prime p ∧ z < p) =
      Nat.primesLE n \ Nat.primesLE z := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_sdiff, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨_, hn⟩, hp, hz⟩
      exact ⟨⟨hn, hp⟩, fun h => (not_le_of_gt hz) h.1⟩
    · rintro ⟨⟨hn, hp⟩, hz⟩
      exact ⟨⟨hp.one_le, hn⟩, hp, lt_of_not_ge (fun he => hz ⟨he, hp⟩)⟩
  unfold primeRangeCount
  rw [he, Finset.card_sdiff_of_subset (Nat.primesLE_mono h)]
  simp

theorem prime_window_bounds {x z u : ℕ} (hz : 1 < z) (hu : u ≤ x/(z+1)) (hzx : z ≤ x)
    {ε : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 1)
    (pnt : ∀ n : ℕ, z ≤ n → n ≤ x →
      (1-ε)*(n:ℝ)/Real.log n ≤ (Nat.primeCounting n:ℝ) ∧
      (Nat.primeCounting n:ℝ) ≤ (1+ε)*(n:ℝ)/Real.log n) :
    (∀ m∈Finset.Icc 1 (x/(z+1)),
      (primeRangeCount z (x/m):ℝ) ≤ ((1+ε)*x/Real.log z)/m) ∧
    (∀ m∈Finset.Icc 1 u,
      ((1-ε)*((x:ℝ)-u)/Real.log x)/m - Nat.primeCounting z ≤
        (primeRangeCount z (x/m):ℝ)) := by
  have hlogz : 0 < Real.log (z:ℝ) := Real.log_pos (by exact_mod_cast hz)
  have hlogx : 0 < Real.log (x:ℝ) := Real.log_pos (by exact_mod_cast hz.trans_le hzx)
  have hmdata (m : ℕ) (hm : m ∈ Finset.Icc 1 (x/(z+1))) :
      0 < (m:ℝ) ∧ z ≤ x/m ∧ x/m ≤ x := by
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
    have hm0 : 0 < m := hm1
    have hprod : m*(z+1) ≤ x := (Nat.le_div_iff_mul_le (by omega)).mp hm2
    exact ⟨by exact_mod_cast hm0,
      (Nat.le_div_iff_mul_le hm0).mpr (by nlinarith), Nat.div_le_self ..⟩
  have hcount (n : ℕ) (h : z ≤ n) :
      (primeRangeCount z n : ℝ) = (Nat.primeCounting n:ℝ) - Nat.primeCounting z := by
    rw [primeRangeCount_eq z n h, Nat.cast_sub (Nat.monotone_primeCounting h)]
  constructor
  · intro m hm
    obtain ⟨hm0, hmn, hnx⟩ := hmdata m hm
    have hlog : Real.log (z:ℝ) ≤ Real.log ((x/m:ℕ):ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hmn)
    have hnf : ((x/m:ℕ):ℝ) ≤ (x:ℝ)/m := (le_div_iff₀ hm0).mpr (by
      exact_mod_cast Nat.div_mul_le_self x m)
    have hh := (pnt (x/m) hmn hnx).2
    calc
      _ ≤ (Nat.primeCounting (x/m):ℝ) := by rw [hcount _ hmn]; exact sub_le_self _ (by positivity)
      _ ≤ _ := hh.trans (calc
        _ ≤ (1+ε)*((x/m:ℕ):ℝ)/Real.log z :=
          div_le_div_of_nonneg_left (by positivity) hlogz hlog
        _ ≤ (1+ε)*((x:ℝ)/m)/Real.log z :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnf (by positivity)) hlogz.le
        _ = _ := by ring)
  · intro m hm
    obtain ⟨hm1, hmu⟩ := Finset.mem_Icc.mp hm
    obtain ⟨hm0, hmn, hnx⟩ := hmdata m (Finset.mem_Icc.mpr ⟨hm1, hmu.trans hu⟩)
    have hlog : Real.log ((x/m:ℕ):ℝ) ≤ Real.log (x:ℝ) :=
      Real.log_le_log (by exact_mod_cast (show 0 < x/m by omega)) (by exact_mod_cast hnx)
    have hlogn : 0 < Real.log ((x/m:ℕ):ℝ) := Real.log_pos (by exact_mod_cast hz.trans_le hmn)
    have hnf : ((x:ℝ)-u)/m ≤ ((x/m:ℕ):ℝ) := by
      apply (div_le_iff₀ hm0).mpr
      have hrem := Nat.mod_lt x (show 0<m from hm1)
      have heq := Nat.mod_add_div x m
      have hrem' : ((x%m:ℕ):ℝ) ≤ u := by exact_mod_cast hrem.le.trans hmu
      have heq' : ((x%m:ℕ):ℝ) + (m:ℝ)*((x/m:ℕ):ℝ) = x := by exact_mod_cast heq
      linarith
    rw [hcount _ hmn]
    apply sub_le_sub_right
    calc
      _ = (1-ε)*(((x:ℝ)-u)/m)/Real.log x := by ring
      _ ≤ (1-ε)*((x/m:ℕ):ℝ)/Real.log x :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnf (sub_nonneg.mpr he')) hlogx.le
      _ ≤ (1-ε)*((x/m:ℕ):ℝ)/Real.log ((x/m:ℕ):ℝ) :=
        div_le_div_of_nonneg_left (mul_nonneg (sub_nonneg.mpr he') (by positivity)) hlogn hlog
      _ ≤ _ := (pnt (x/m) hmn hnx).1

#print axioms primeRangeCount_eq
#print axioms prime_window_bounds
end BalancedPrimeMass
