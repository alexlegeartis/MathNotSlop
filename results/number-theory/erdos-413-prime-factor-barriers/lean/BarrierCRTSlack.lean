import BarrierGridLimits
open Filter Topology
namespace OSP.Erdos413

theorem cube_over_exponential :
    Tendsto (fun L : ℝ => L^3/Real.exp L) atTop (𝓝 0) := by
  refine (Real.tendsto_exp_div_pow_atTop 3).inv_tendsto_atTop.congr ?_
  intro L
  change (Real.exp L/L^3)⁻¹ = _
  rw [inv_div]

theorem crt_exponent_budget (C : ℝ) (hC : 0<C) :
    ∀ᶠ L : ℝ in atTop, ∀ m r K : ℕ,
    0<m → (m:ℝ)≤C*L → ((K+r:ℕ):ℝ)≤(C/5)*L^2 →
    Real.log (r+1:ℕ)+((K+r:ℕ):ℝ)*Real.log ((m:ℝ)*upperIndex C L) ≤
    (3/10)*Real.exp L := by
  have H := (cube_over_exponential.const_mul (C+C*C)).const_mul 10
  rw [mul_zero,mul_zero] at H
  have Hd := (tendsto_order.1 H).2 1 (by norm_num)
  filter_upwards [eventually_ge_atTop (1:ℝ), Hd,
    (upperIndex_atTop hC).eventually_gt_atTop 0] with L hL hD hI
  intro m r K hm hmb hkr
  have hL0 : 0<L := by linarith
  have hL2 : 0<L^2 := by positivity
  have hR : (0:ℝ)<(r+1:ℕ) := by positivity
  have hMm : (0:ℝ)<m := Nat.cast_pos.mpr hm
  have hII : (0:ℝ)<upperIndex C L := Nat.cast_pos.mpr hI
  have hlogI : Real.log (upperIndex C L:ℝ) ≤ upperLog C L := by
    have H := Real.log_le_log hII
      (Nat.floor_le (Real.exp_pos (upperLog C L)).le : (upperIndex C L:ℝ) ≤ Real.exp (upperLog C L))
    rwa [Real.log_exp] at H
  have hlogm : Real.log (m:ℝ) ≤ C*L :=
    (Real.log_le_sub_one_of_pos hMm).trans (by linarith)
  have hlogr : Real.log (r+1:ℕ) ≤ (C/5)*L^2 := by
    have h := Real.log_le_sub_one_of_pos hR
    push_cast at h hkr ⊢
    linarith [Nat.cast_nonneg (α:=ℝ) K]
  have hlogP : Real.log ((m:ℝ)*upperIndex C L) ≤ C*L + upperLog C L := by
    rw [Real.log_mul hMm.ne' hII.ne']
    linarith
  have hUL : 0≤upperLog C L := by unfold upperLog; positivity
  have hA := mul_le_mul_of_nonneg_left hlogP (Nat.cast_nonneg (α:=ℝ) (K+r))
  have hB := mul_le_mul_of_nonneg_right hkr (add_nonneg (mul_nonneg hC.le hL0.le) hUL)
  have heq : (C/5*L^2)*upperLog C L = Real.exp L/5 := by
    rw [upperLog]
    field_simp [hC.ne',hL0.ne']
    <;> ring
  have hs : C/5*L^2 + C/5*L^2*(C*L) ≤ (C+C*C)*L^3 := by
    have hL' : L^2≤L^3 := by
      have hh := mul_le_mul_of_nonneg_left hL (sq_nonneg L)
      nlinarith only [hh]
    have hC5 : 0≤C/5 := by positivity
    have H1 := mul_le_mul_of_nonneg_left hL' hC5
    have H2 : 0≤C*L^3 := mul_nonneg hC.le (pow_nonneg hL0.le _)
    have H3 : 0≤(C*C)*L^3 := mul_nonneg (mul_nonneg hC.le hC.le) (pow_nonneg hL0.le _)
    nlinarith only [H1,H2,H3]
  have he : (C+C*C)*L^3 < Real.exp L/10 := by
    change 10 * ((C+C*C) * (L^3/Real.exp L)) < 1 at hD
    have hh := (lt_div_iff₀ (by norm_num : (0:ℝ)<10)).2 (show (C+C*C)*L^3*10<Real.exp L by
      have hh' := (div_lt_iff₀ (Real.exp_pos L)).1
        (show (10*((C+C*C)*L^3))/Real.exp L<1 by convert hD using 1; ring)
      linarith)
    exact hh
  nlinarith only [hlogr,hA,hB,heq,hs,he]

#print axioms crt_exponent_budget
end OSP.Erdos413
