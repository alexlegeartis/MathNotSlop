import PrimeAsympt
open Finset Filter Asymptotics
open scoped BigOperators Topology
namespace Erdos945

noncomputable def polylog (k : ℕ) : ℝ := Real.log k ^ 2 * Real.log (Real.log k)
noncomputable def partSize (B : ℝ) (k : ℕ) : ℕ := ⌈B*polylog k⌉₊

theorem polylog_atTop : Tendsto polylog atTop atTop := by
  have hh := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hs := hh.atTop_mul_atTop₀ hh
  have he : polylog = (fun x : ℕ => Real.log x * Real.log x * Real.log (Real.log x)) := by
    funext x
    simp [polylog,pow_two]
  rw [he]
  exact hs.atTop_mul_atTop₀ (Real.tendsto_log_atTop.comp hh)

theorem partSize_atTop (B : ℝ) (hB : 0 < B) : Tendsto (partSize B) atTop atTop :=
  tendsto_nat_ceil_atTop.comp (polylog_atTop.const_mul_atTop hB)

theorem partSize_bounds (B C : ℝ) (hB : 0 < B) (hBC : B < C) :
    ∀ᶠ k : ℕ in atTop, B*polylog k ≤ (partSize B k:ℝ) ∧ (partSize B k:ℝ) ≤ C*polylog k := by
  have hh := (polylog_atTop.const_mul_atTop (sub_pos.2 hBC)).eventually_ge_atTop 1
  have hp := polylog_atTop.eventually_ge_atTop 0
  filter_upwards [hh,hp] with k hk hpos
  refine ⟨Nat.le_ceil _, ?_⟩
  have hg := Nat.ceil_lt_add_one (mul_nonneg hB.le hpos)
  dsimp only [partSize]
  nlinarith

theorem partSize_enough (hr : HardyRamanujanInput) (B C J q : ℝ)
    (hB : 0<B) (hBC : B<C) (hJ : 2<J) (hq : 0<q) (hqp : q<2*Real.pi)
    (hbudget : 3*J ≤ q^2*B) :
    ∀ᶠ k : ℕ in atTop, k ≤ (primeDict (partSize B k)).card := by
  have hC := hB.trans hBC
  have hL := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hS := partSize_atTop B hB
  have hL₂ := Real.tendsto_log_atTop.comp hL
  have hsmall := ((isLittleO_log_rpow_atTop (sub_pos.2 hJ)).comp_tendsto hL).bound (show 0<1/C by positivity)
  have hHR := hS.eventually (hr_eventually hr q hq hqp)
  have hSlog := (Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hS)).eventually_gt_atTop 0
  filter_upwards [hsmall,hHR,partSize_bounds B C hB hBC,hL.eventually_gt_atTop 0,
    hL₂.eventually_gt_atTop 0,hSlog,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 0,
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hS).eventually_gt_atTop 0]
    with k hsmall hHR hBounds hl hll hLs hk hs
  let L := Real.log k
  let S := partSize B k
  change 0<L at hl
  change 0<Real.log L at hll
  change 0<Real.log (S:ℝ) at hLs
  change 0 < (S:ℝ) at hs
  have hh : C*Real.log L ≤ L^(J-2) := by
    change ‖Real.log L‖ ≤ (1/C)*‖L^(J-2)‖ at hsmall
    simp only [Real.norm_eq_abs, abs_of_pos hll,abs_of_nonneg (Real.rpow_nonneg hl.le _)] at hsmall
    have := mul_le_mul_of_nonneg_left hsmall hC.le
    rwa [← mul_assoc, mul_one_div, div_self hC.ne',one_mul] at this
  have hlog : Real.log (S:ℝ) ≤ J*Real.log L := by
    rw [← Real.log_rpow hl]
    apply Real.log_le_log hs
    calc
      _ ≤ C*polylog k := hBounds.2
      _ = L^2*(C*Real.log L) := by dsimp [polylog,L]; ring
      _ ≤ L^2*L^(J-2) := mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by
        rw [← Real.rpow_natCast L 2]
        change L^(2:ℝ)*L^(J-2)=L^J
        rw [← Real.rpow_add hl,show (2:ℝ)+(J-2)=J by ring]
  have hd : 0 < 3*Real.log (S:ℝ) := by positivity
  have hsq : L^2 ≤ q^2*((S:ℝ)/(3*Real.log S)) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hd).2
    have h₁ := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 3*L^2 by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hbudget (show 0≤L^2*Real.log L by positivity)
    have h₃ := mul_le_mul_of_nonneg_left hBounds.1 (show 0≤q^2 by positivity)
    change q^2*(B*(L^2*Real.log L)) ≤ q^2*(S:ℝ) at h₃
    nlinarith
  have hroot : L ≤ q*Real.sqrt ((S:ℝ)/(3*Real.log S)) := by
    have hu := Real.sq_sqrt (div_nonneg hs.le hd.le)
    have hv : (L:ℝ)^2 ≤ (q*Real.sqrt ((S:ℝ)/(3*Real.log S)))^2 := by
      rwa [mul_pow,hu]
    exact (sq_le_sq₀ hl.le (mul_nonneg hq.le (Real.sqrt_nonneg _))).1 hv
  have he : Real.log k ≤ Real.log ((primeDict S).card) := hroot.trans hHR
  have hpos : 0 < ((primeDict S).card:ℝ) := by
    have z := (Nat.cast_nonneg (α := ℝ) (primeDict S).card)
    by_contra! h
    have hh : ((primeDict S).card : ℝ) = 0 := by linarith
    rw [hh,Real.log_zero] at he
    exact hl.not_ge he
  exact_mod_cast (Real.log_le_log_iff hk hpos).1 he

#print axioms partSize_enough
end Erdos945
