import PorodRosenthal.Basic

/-! # The half-integer lattice

For odd b write λ − b/2 = z + 1/2. The harmonic primitive H(z) is even in z.
The positive half-lattice has an exact expansion by simple fractions of one sign.
-/

noncomputable section
open Finset Real
namespace PorodRosenthal

variable {ι : Type*} [DecidableEq ι] {x : ι → ℤ} {s : Finset ι} {j : ι}

lemma dd_affine (hx : Function.Injective x) (hj : j ∈ s) (f : ℤ → ℝ) (a : ℝ) :
    dd x s (fun z => (a - z) * f z) =
      (a - x j) * dd x s f - dd x (s.erase j) f := by
  rw [dd_erase hx f hj, dd, dd, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl (fun _ _ => by ring)

/-- A simple pole on either side of the nodes. -/
lemma dd_pole (hx : Function.Injective x) (hs : 0 < s.card) (a b : ℝ)
    (h : ∀ i ∈ s, a + b * x i ≠ 0) :
    dd x s (fun z => 1 / (a + b * z)) =
      (-b)^(s.card-1) / ∏ i ∈ s, (a + b * x i) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hc : s.card = 1
    · obtain ⟨i,rfl⟩ := card_eq_one.mp hc
      simp [dd,denom]
    obtain ⟨j,hj⟩ := card_pos.mp hs
    let f (z : ℤ) := 1 / (a + b*z)
    have hc' := dd_constant (s := s) (c := 1) (f := fun _ => 1) hx (fun _ _ => rfl) hs
    rw [if_neg hc] at hc'
    have he : (a + b*x j) * dd x s f + b * dd x (s.erase j) f = 0 := by
      rw [← hc', dd_erase hx f hj, dd, dd, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl (fun i hi => ?_)
      change _ = 1 / denom x s i
      dsimp [f]
      rw [← mul_assoc b, ← add_mul, show a + b*x j + b*((x i : ℝ) - x j) = a + b*x i by ring,
        ← mul_div_assoc, mul_one_div_cancel (h i hi)]
    change dd x s f = _
    have hm : 0 < (s.erase j).card := by rw [card_erase_of_mem hj]; omega
    have hh := ih _ (erase_ssubset hj) hm (fun _ hi => h _ (mem_of_mem_erase hi))
    change dd x (s.erase j) f = _ at hh
    rw [hh] at he
    rw [← mul_prod_erase _ (fun i => a + b * x i) hj,
      show s.card - 1 = (s.erase j).card - 1 + 1 by rw [card_erase_of_mem hj]; omega,
      pow_succ, mul_comm (a + b * x j), ← div_div]
    apply (eq_div_iff (h j hj)).mpr
    rw [mul_div_right_comm]
    linarith

namespace Half

def A (r : ℕ) : ℝ := (r : ℝ) + 1/2

def piece (r : ℕ) (z : ℤ) : ℝ := 1 / A r - 1 / (A r + |(z : ℝ)|)

def H (z : ℤ) : ℝ := ∑' r : ℕ, piece r z

/-- The sign and factorial normalization of this polynomial are immaterial. -/
def poly (m : ℕ) (z : ℤ) : ℝ := ∏ h ∈ range m, (A h - z)

def oddKernel : ℕ → ℤ → ℝ
  | 0, z => 1 / (1/2 + z : ℝ)
  | m+1, z => poly m z * H z

lemma A_pos (r : ℕ) : 0 < A r := by unfold A; positivity

lemma abs_le_rad (z : ℤ) : |(z : ℝ)| ≤ rad z := by
  have ha : 2*(z : ℝ)-1 ≤ rad z := le_abs_self _
  have hb : -(2*(z : ℝ)-1) ≤ rad z := neg_le_abs _
  exact abs_le.mpr ⟨by linarith [rad_one z], by linarith [rad_one z]⟩

lemma rad_le (z : ℤ) (r : ℕ) : rad z ≤ 2 * (A r + |(z : ℝ)|) := by
  unfold rad A
  rw [abs_le]
  constructor <;> linarith [le_abs_self (z : ℝ), neg_le_abs (z : ℝ), Nat.cast_nonneg (α := ℝ) r]

def major (e : ℝ) (r : ℕ) := 1 / (A r)^(e+1)

lemma major_summable {e : ℝ} (he : 0 < e) : Summable (major e) := by
  have h := (Real.summable_one_div_nat_add_rpow (1/2) (e+1)).mpr (by linarith)
  exact h.congr fun r => by change 1 / |A r| ^ (e + 1) = _; rw [abs_of_pos (A_pos _)]; rfl

lemma piece_nonneg (r : ℕ) (z : ℤ) : 0 ≤ piece r z :=
  sub_nonneg.mpr (one_div_le_one_div_of_le (A_pos _) (le_add_of_nonneg_right (abs_nonneg _)))

/-- Interpolation between the trivial 1/A bound and the |z|/A² bound. -/
lemma piece_bound {e : ℝ} (he : 0 < e) (he' : e ≤ 1) (r : ℕ) (z : ℤ) :
    piece r z ≤ major e r * rad z ^ e := by
  have ha := A_pos r
  have hb : 0 < A r + |(z : ℝ)| := by positivity
  rw [major, rpow_add_one ha.ne']
  by_cases h : A r ≤ rad z
  · have hh := rpow_le_rpow ha.le h he.le
    unfold piece
    field_simp
    linarith [mul_le_mul_of_nonneg_left hh hb.le, mul_pos ha (rpow_pos_of_pos ha e)]
  · have hr := rad_pos z
    have hq : rad z / A r ≤ 1 := (div_le_one ha).mpr (le_of_not_ge h)
    have hl : rad z / A r ≤ (rad z / A r)^e := by
      simpa using rpow_le_rpow_of_exponent_ge (show 0 < rad z / A r by positivity) hq he'
    rw [div_rpow hr.le ha.le] at hl
    unfold piece
    field_simp at hl ⊢
    linarith [mul_le_mul_of_nonneg_left (abs_le_rad z) (rpow_pos_of_pos ha e).le,
      mul_nonneg (abs_nonneg (z : ℝ)) (rpow_pos_of_pos hr e).le]

lemma hasSum_piece (z : ℤ) : HasSum (fun r => piece r z) (H z) := by
  apply Summable.hasSum
  exact Summable.of_nonneg_of_le (fun r => piece_nonneg r z)
    (fun r => piece_bound zero_lt_one le_rfl r z) ((major_summable zero_lt_one).mul_right _)

lemma hasSum_dd (s : Finset ι) (x : ι → ℤ) (m : ℕ) :
    HasSum (fun r => dd x s (fun z => poly m z * piece r z)) (dd x s (oddKernel (m+1))) := by
  exact hasSum_sum (s := s) (f := fun i r => poly m (x i) * piece r (x i) / denom x s i)
    (fun i _ => ((hasSum_piece _).mul_left _).div_const _)

lemma hasSum_dd_H (s : Finset ι) (x : ι → ℤ) :
    HasSum (fun r => dd x s (piece r)) (dd x s H) := by
  exact hasSum_sum (s := s) (f := fun i r => piece r (x i) / denom x s i)
    (fun i _ => (hasSum_piece _).div_const _)

lemma piece_side (hx : Function.Injective x) (hs : 1 < s.card) (r : ℕ)
    {b : ℝ} (hb : ∀ i ∈ s, |(x i : ℝ)| = b * x i) :
    dd x s (piece r) = -((-b)^(s.card-1) / ∏ i ∈ s, (A r + |(x i : ℝ)|)) := by
  have hp := A_pos r
  have h₀ := dd_constant (s := s) (c := 1 / A r) (f := fun _ => 1 / A r)
    hx (fun _ _ => rfl) (by omega)
  rw [if_neg (by omega)] at h₀
  have ht : dd x s (piece r) = dd x s (fun _ => 1 / A r) -
      dd x s (fun z => 1 / (A r + b * z)) := by
    rw [dd, dd, dd, ← sum_sub_distrib]
    refine sum_congr rfl (fun i hi => ?_)
    rw [piece, hb i hi, sub_div]
  rw [ht, h₀, zero_sub, dd_pole hx (by omega)]
  · congr 2
    exact prod_congr rfl fun i hi => by rw [hb i hi]
  · intro i hi
    rw [← hb i hi]
    positivity

end Half
end PorodRosenthal
