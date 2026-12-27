import PorodRosenthal.OddKernel

/-! # The finite-difference identities for the two coefficient kernels -/

noncomputable section
open Finset Filter
namespace PorodRosenthal

def delta (f : ℤ → ℝ) (z : ℤ) := f (z+1) - f z

lemma delta_mul (d : ℕ) (a : ℝ) (f : ℤ → ℝ) :
    delta^[d] (fun z => a * f z) = fun z => a * (delta^[d] f) z := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' delta d f, ih]
    funext z
    simp [delta, mul_sub]

lemma delta_kernel (d : ℕ) : delta (kernel (d+1)) = fun z => -1 * kernel d z := by
  funext z
  rcases lt_trichotomy z 0 with h | rfl | h
  · have he : (-z).toNat = (-(z+1)).toNat + 1 := by omega
    cases d with
    | zero => simp [delta, kernel, h.le, h.ne, show z+1 ≤ 0 by omega]
    | succ m =>
      simp only [delta, kernel, if_pos (show z+1 ≤ 0 by omega), if_pos h.le, he,
        show (-(z+1)).toNat + 1 + (m+1) = ((-(z+1)).toNat+1+m)+1 by omega,
        Nat.choose_succ_succ', Nat.cast_add]
      rw [show (-(z+1)).toNat + (m+1) = (-(z+1)).toNat+1+m by omega]
      ring
  · simp [delta, kernel_pos_node _ (show (0 : ℤ) < 1 by decide)]
  · rw [delta, kernel_pos_node _ (by omega), kernel_pos_node _ h, kernel_pos_node _ h]
    ring

theorem even_primitive (d : ℕ) (z : ℤ) :
    delta^[d] (kernel d) z = (-1 : ℝ)^d * (if z = 0 then 1 else 0) := by
  induction d with
  | zero => simp [kernel]
  | succ d ih =>
    rw [Function.iterate_succ_apply, delta_kernel, delta_mul]
    dsimp only
    rw [ih, pow_succ]
    ring

namespace Half

lemma H_neg (z : ℤ) : H (-z) = H z := by simp [H, piece]

private lemma H_nonneg {z : ℤ} (hz : 0 ≤ z) : H (z+1) - H z = 1/(1/2 + (z : ℝ)) := by
  let f (r : ℕ) := 1 / (A r + (z : ℝ))
  have ht : Tendsto (fun r : ℕ => A r + (z : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (f := fun r : ℕ => (r : ℝ)) (fun r => ?_) tendsto_natCast_atTop_atTop
    unfold A
    linarith [show (0 : ℝ) ≤ z by exact_mod_cast hz]
  have hf : Tendsto f atTop (nhds 0) := by
    simpa only [f, one_div, Pi.inv_def] using ht.inv_tendsto_atTop
  have hd (r : ℕ) : piece r (z+1) - piece r z = f r - f (r+1) := by
    simp only [piece, f, A, abs_of_nonneg (by exact_mod_cast hz : (0 : ℝ) ≤ z),
      abs_of_nonneg (by exact_mod_cast (show 0 ≤ z+1 by omega) : (0 : ℝ) ≤ ((z+1 : ℤ) : ℝ))]
    push_cast
    rw [show (r : ℝ) + 1 + 1/2 + z = r + 1/2 + ((z : ℝ)+1) by ring]
    ring
  have hh := ((hasSum_piece (z+1)).sub (hasSum_piece z)).tendsto_sum_nat
  simp only [hd, sum_range_sub'] at hh
  have hh' : Tendsto (fun n => f 0 - f n) atTop (nhds (f 0 - 0)) := tendsto_const_nhds.sub hf
  simpa [f,A] using tendsto_nhds_unique hh hh'

theorem H_step (z : ℤ) : H (z+1) - H z = 1 / (1/2 + (z : ℝ)) := by
  rcases le_or_gt 0 z with hz | hz
  · exact H_nonneg hz
  have h := H_nonneg (z := -(z+1)) (by omega)
  rw [show -(z+1)+1 = -z by omega, H_neg, H_neg] at h
  push_cast at h
  rw [show (1 : ℝ)/2 + -((z : ℝ)+1) = -(1/2 + (z : ℝ)) by ring, div_neg] at h
  linarith

private lemma poly_step (m : ℕ) (z : ℤ) :
    poly (m+1) (z+1) = poly m z * -(1/2 + (z : ℝ)) := by
  rw [poly, prod_range_succ', poly]
  congr 1
  · refine prod_congr rfl (fun i _ => ?_)
    unfold A
    push_cast
    ring
  · unfold A
    push_cast
    ring

private lemma poly_delta (m : ℕ) (c : ℝ) :
    delta (fun z => poly (m+1) z * (H z + c)) = fun z =>
      -((m : ℝ)+1) * (poly m z * (H z + (c + 1/((m : ℝ)+1)))) := by
  funext z
  have hn : 1/2 + (z : ℝ) ≠ 0 := by
    rcases le_or_gt 0 z with hz | hz
    · linarith [show (0 : ℝ) ≤ z by exact_mod_cast hz]
    · linarith [show (z : ℝ) ≤ -1 by exact_mod_cast (show z ≤ -1 by omega)]
  rw [delta, poly_step, show poly (m+1) z = poly m z * (A m - z) from prod_range_succ _ _,
    show H (z+1) = 1 / (1/2 + (z : ℝ)) + H z from (sub_eq_iff_eq_add.mp (H_step z))]
  rw [show A m - (z : ℝ) = m+1-(1/2+(z : ℝ)) by unfold A; ring]
  generalize 1/2 + (z : ℝ) = w at hn ⊢
  field_simp
  ring

private lemma poly_primitive (m : ℕ) (c : ℝ) (z : ℤ) :
    delta^[m+1] (fun w => poly m w * (H w + c)) z =
      ((-1 : ℝ)^m * m.factorial) * (1 / (1/2 + (z : ℝ))) := by
  induction m generalizing c with
  | zero =>
    simp [delta, poly, H_step]
  | succ m ih =>
    rw [Function.iterate_succ_apply, poly_delta, delta_mul]
    dsimp only
    rw [ih, pow_succ, Nat.factorial_succ]
    push_cast
    ring

theorem odd_primitive (m : ℕ) (z : ℤ) :
    delta^[m+1] (oddKernel (m+1)) z =
      ((-1 : ℝ)^m * m.factorial) * (1 / (1/2 + (z : ℝ))) := by
  rw [show oddKernel (m+1) = (fun w => poly m w * (H w + 0)) by
    funext w; simp [oddKernel], poly_primitive]

end Half
end PorodRosenthal
