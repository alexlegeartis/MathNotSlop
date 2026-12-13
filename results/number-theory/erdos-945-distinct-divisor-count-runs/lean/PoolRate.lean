import PrimeAsympt
open Finset Filter Asymptotics
open scoped BigOperators Topology
namespace Erdos945
noncomputable def cutoff (g : ℝ) (k : ℕ) : ℕ := ⌈(k:ℝ)^g⌉₊

theorem cutoff_atTop (g : ℝ) (hg : 0<g) : Tendsto (cutoff g) atTop atTop :=
  tendsto_nat_ceil_atTop.comp ((tendsto_rpow_atTop hg).comp (tendsto_natCast_atTop_atTop (R := ℝ)))

theorem cutoff_upper (g R : ℝ) (hg : 0<g) (hgR : g<R) :
    ∀ᶠ k : ℕ in atTop, Real.log (cutoff g k) ≤ R*Real.log k := by
  let C := (Nat.cast : ℕ → ℝ)
  have hc : Tendsto C atTop atTop := tendsto_natCast_atTop_atTop
  have ha := ((tendsto_rpow_atTop (sub_pos.2 hgR)).comp hc).eventually_ge_atTop 2
  filter_upwards [ha,hc.eventually_ge_atTop 1] with k hk h₁
  have hpos : (0:ℝ)<k := zero_lt_one.trans_le h₁
  have hkg : 0 < (k:ℝ)^g := Real.rpow_pos_of_pos hpos _
  have hx : (0:ℝ)<(cutoff g k:ℕ) := hkg.trans_le (Nat.le_ceil _)
  have hg1 : (1:ℝ) ≤ (k:ℝ)^g := Real.one_le_rpow h₁ hg.le
  rw [← Real.log_rpow hpos]
  apply Real.log_le_log hx
  calc
    _ ≤ (k:ℝ)^g+1 := (Nat.ceil_lt_add_one hkg.le).le
    _ ≤ 2*((k:ℝ)^g) := by linarith
    _ ≤ (k:ℝ)^(R-g)*((k:ℝ)^g) := mul_le_mul_of_nonneg_right hk hkg.le
    _ = _ := by rw [← Real.rpow_add hpos,sub_add_cancel]

theorem cutoff_count (pnt : PrimeNumberInputs) (g R C : ℝ) (hg : 1<g)
    (hgR : g<R) (hC : 0<C) (S : ℕ → ℕ)
    (hS : ∀ᶠ k : ℕ in atTop, (S k:ℝ) ≤ C*Real.log k^3) :
    ∀ᶠ k : ℕ in atTop, 0 < cutoff g k ∧ 16*k ≤ cutoff g k ∧
      (k:ℝ)*((S k:ℝ)+16) ≤ piCount (cutoff g k) := by
  have hR : 0<R := zero_lt_one.trans (hg.trans hgR)
  have hU := cutoff_atTop g (zero_lt_one.trans hg)
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hh := Real.tendsto_log_atTop.comp hn
  have hsmall := ((isLittleO_log_rpow_rpow_atTop 4 (sub_pos.2 hg)).comp_tendsto
    hn).bound (show 0<1/(2*R*(C+16)) by positivity)
  have h₁₆ := ((tendsto_rpow_atTop (sub_pos.2 hg)).comp hn).eventually_ge_atTop 16
  filter_upwards [hU.eventually (pnt_eventually pnt), cutoff_upper g R (zero_lt_one.trans hg) hgR,
    hS,hsmall,h₁₆, hU.eventually_gt_atTop 1, hh.eventually_ge_atTop 1,hn.eventually_gt_atTop 0]
    with k hP hLU hSk hsm hG hU' hL hk
  let U := cutoff g k
  let L := Real.log k
  have hu : (1:ℝ)<(U:ℝ) := by exact_mod_cast hU'
  have hlogu := Real.log_pos hu
  have hn₁ : ∀ x : ℝ, x^(4:ℝ)=x^4 := fun x => by norm_cast
  change ‖L^(4:ℝ)‖ ≤ (1/(2*R*(C+16)))*‖(k:ℝ)^(g-1)‖ at hsm
  rw [hn₁, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.rpow_nonneg hk.le _)] at hsm
  have hnat : (k:ℝ)^(g-1)*(k:ℝ) ≤ U := by
    calc
      _ = (k:ℝ)^(g-1)*(k:ℝ)^(1:ℝ) := by rw [Real.rpow_one]
      _ = (k:ℝ)^g := by rw [← Real.rpow_add hk,sub_add_cancel]
      _ ≤ _ := Nat.le_ceil _
  have hQ : (16:ℝ)*(k:ℝ) ≤ U :=
    (mul_le_mul_of_nonneg_right hG hk.le).trans hnat
  have hbig : 2*R*(C+16)*L^4 ≤ (k:ℝ)^(g-1) := by
    have Hpos : 0 < 2*R*(C+16) := by positivity
    have hh := mul_le_mul_of_nonneg_left hsm Hpos.le
    have he : (2 * R * (C + 16)) * (1 / (2 * R * (C + 16)) * (k:ℝ)^(g-1)) = (k:ℝ)^(g-1) := by
      rw [← mul_assoc, mul_one_div, div_self Hpos.ne',one_mul]
    exact he ▸ hh
  have hcc : 2*((S k:ℝ)+16)*Real.log U ≤ (k:ℝ)^(g-1) := by
    have hpL : 1≤L^3 := one_le_pow₀ hL
    have hs' : (S k:ℝ)+16 ≤ (C+16)*L^3 := by
      have hh := mul_le_mul_of_nonneg_left hpL (show 0≤(16:ℝ) by norm_num)
      change (S k:ℝ) ≤ C*L^3 at hSk
      nlinarith
    calc
      _ ≤ (2*((C+16)*L^3))*(R*L) := by
        exact mul_le_mul (by linarith) hLU hlogu.le (by positivity)
      _ = 2*R*(C+16)*L^4 := by ring
      _ ≤ _ := hbig
  have hen : (k:ℝ)*((S k:ℝ)+16) ≤ piCount U := by
    have h₁ := mul_le_mul_of_nonneg_right hcc hk.le
    have h₂ : (k:ℝ)*((S k:ℝ)+16)*(2*Real.log U) ≤ 2*(piCount U*Real.log U) := by
      calc
        _ = (2*((S k:ℝ)+16)*Real.log U)*(k:ℝ) := by ring
        _ ≤ _ := h₁.trans (hnat.trans hP.1)
    have h₃ : 2*(piCount U*Real.log U) = piCount U*(2*Real.log U) := by ring
    rw [h₃] at h₂
    exact le_of_mul_le_mul_right h₂ (by positivity)
  exact ⟨by omega,by exact_mod_cast hQ, hen⟩

#print axioms cutoff_count
end Erdos945
