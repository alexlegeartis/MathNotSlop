import PorodRosenthal.OddLower
import PorodRosenthal.Differences

/-!
# Sharp threshold for the Porod–Rosenthal prize sum (24 March 1994)

Source: https://probability.ca/jeff/ftpdir/open.pdf.
See `PorodRosenthal/Prize.lean` for the printed summand and the two conventions
at the negative lower index. This project concerns the numerical series.
-/

noncomputable section
open Finset
namespace PorodRosenthal

variable {n a k : ℕ}

/-- For n ≥ 2, the exact strict threshold for the absolute-power series.
The special case 2a = n−1 uses the constant-term convention. -/
theorem absolute_iff (hn : 2 ≤ n) (ha : 2*a+1 ≤ n) {r : ℝ} (hr : 0 ≤ r) :
    Summable (absoluteTerm (n := n) a r) ↔
      max ((n : ℝ)^2 / (2 * (2*a+1))) ((n : ℝ) - 1/2) < r := by
  rw [absoluteTerm_eq ha, Equiv.summable_iff, centered_iff hn (p := 2*a+1) (by omega)
    (by omega) (by positivity), max_lt_iff, div_lt_iff₀ (by positivity)]
  push_cast
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

/-- The integer-power prize sum with its original sign. Includes k = 0. -/
theorem prize_iff (hn : 2 ≤ n) (ha : 2*a+1 ≤ n) :
    Summable (prizeTerm (n := n) .extract a k) ↔
      n^2 < 2*k*(2*a+1) ∧ n ≤ k := by
  rw [prizeTerm_eq, absoluteTerm_eq ha, Equiv.summable_iff,
    centered_iff hn (p := 2*a+1) (by omega) (by omega) (by positivity)]
  have h₂ : 2*(n : ℝ)-1 < 2*k ↔ 2*n < 2*k+1 := by
    rw [sub_lt_iff_lt_add]
    exact_mod_cast Iff.rfl
  rw [h₂]
  exact and_congr (by norm_cast) (by omega)

/-- The least number of steps, including integer equality in the divergent range. -/
theorem least_steps (hn : 2 ≤ n) (ha : 2*a+1 ≤ n) :
    Summable (prizeTerm (n := n) .extract a k) ↔
      max n (n^2 / (2*(2*a+1)) + 1) ≤ k := by
  rw [prize_iff hn ha, max_le_iff, Nat.add_one_le_iff, Nat.div_lt_iff_lt_mul (by positivity),
    mul_comm 2 k, mul_assoc k]
  exact and_comm

/-- In the ordinary range the two conventions agree, term by term. -/
theorem ordinary_range (ha : 2*a+2 ≤ n) (y : Tuple n) :
    prizeTerm .vanish a k y = prizeTerm .extract a k y := by
  simp [prizeTerm, coefficient, numerator, show n ≠ 2*a+1 by omega]

/-- If all lower indices −1 give zero, the boundary summand vanishes for k > 0. -/
theorem negative_index_zero (ha : n = 2*a+1) (hk : 0 < k) (y : Tuple n) :
    prizeTerm .vanish a k y = 0 := by
  have h : coefficient .vanish a y = 0 := by simp [coefficient, numerator, ha]
  rw [prizeTerm, h, zero_pow (by omega), zero_mul]

theorem negative_index_summable (ha : n = 2*a+1) (hk : 0 < k) :
    Summable (prizeTerm (n := n) .vanish a k) := by
  exact summable_zero.congr (fun y => (negative_index_zero ha hk y).symm)

/-- For the singleton dimension, extraction has support only at the zero tuple. -/
theorem dimension_one (hk : 0 < k) : Summable (prizeTerm (n := 1) .extract 0 k) := by
  let z : Tuple 1 := ⟨fun _ => 0, fun i j hij => by omega⟩
  apply summable_of_ne_finset_zero (s := {z})
  intro y hy
  have h (i : Fin 1) : y.val i ≠ 0 := by
    intro he
    apply hy
    refine mem_singleton.mpr (Subtype.ext (funext fun j => ?_))
    rw [Subsingleton.elim j i]
    exact he
  have hc : coefficient .extract 0 y = 0 := by
    apply sum_eq_zero
    intro i _
    simp [numerator, h i]
  rw [prizeTerm, hc, zero_pow (by omega), zero_mul]

/-- The companion divided-difference series for angular exponent b.
On the odd lattice λ − b/2 = z + 1/2, so z = λ − (⌊b/2⌋+1).
The constants in the Fourier normalization are omitted. -/
def angularTerm (b : ℕ) (r : ℝ) : Tuple n → ℝ :=
  if b % 2 = 0 then absoluteTerm (b/2) r
  else Half.oddTerm (n-1-b) (2*r) ∘ center (b/2+1)

/-- Numerical series for every integer angular exponent in the companion notes.
The identification with a density on the unitary group is outside this theorem. -/
theorem angularSeries_iff {b : ℕ} (hn : 2 ≤ n) (hb : b < n) {r : ℝ} (hr : 0 ≤ r) :
    Summable (angularTerm (n := n) b r) ↔
      max ((n : ℝ)^2 / (2 * (b+1))) ((n : ℝ) - 1/2) < r := by
  unfold angularTerm
  split
  · rw [absolute_iff hn (by omega) hr, show (2 : ℝ) * ((b/2 : ℕ) : ℝ) = b by
      exact_mod_cast (show 2 * (b/2) = b by omega)]
  · rw [Equiv.summable_iff, Half.odd_iff hn (p := b+1) (by omega) (by omega) (by positivity),
      max_lt_iff, div_lt_iff₀ (by positivity)]
    push_cast
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

#print axioms prize_iff
#print axioms absolute_iff
#print axioms least_steps
#print axioms ordinary_range
#print axioms negative_index_zero
#print axioms negative_index_summable
#print axioms dimension_one
#print axioms angularSeries_iff
#print axioms even_primitive
#print axioms Half.odd_primitive

end PorodRosenthal
