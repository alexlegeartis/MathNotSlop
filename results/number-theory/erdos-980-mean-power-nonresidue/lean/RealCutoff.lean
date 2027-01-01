import Examples

namespace Erd980
open Finset Filter
open scoped Topology BigOperators

lemma floor_log_ratio : Tendsto (fun x : ℝ => Real.log x / Real.log (⌊x⌋₊:ℝ)) atTop (𝓝 1) := by
  have hf : Tendsto (fun x : ℝ => (⌊x⌋₊:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop
  have hfl : Tendsto (fun x : ℝ => Real.log (⌊x⌋₊:ℝ)) atTop atTop := Real.tendsto_log_atTop.comp hf
  have hratio : Tendsto (fun x : ℝ => (⌊x⌋₊:ℝ)/x) atTop (𝓝 1) := tendsto_nat_floor_div_atTop
  have hlog := (Real.continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.comp hratio
  change Tendsto (fun x : ℝ => Real.log ((⌊x⌋₊:ℝ)/x)) atTop (𝓝 (Real.log 1)) at hlog
  rw [Real.log_one] at hlog
  have hprod := hlog.mul hfl.inv_tendsto_atTop
  simp only [zero_mul] at hprod
  have hmain := (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1:ℝ)) atTop (𝓝 1)).sub hprod
  simp only [sub_zero] at hmain
  refine hmain.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ), hf.eventually_gt_atTop 1] with x hx hfx
  have he := Real.log_div (ne_of_gt (by linarith : 0<(⌊x⌋₊:ℝ))) (ne_of_gt (by linarith : 0<x))
  simp only [Function.comp_def,Pi.inv_apply,he]
  field_simp [ne_of_gt (Real.log_pos hfx)]
  ring

/-- Integer cutoffs and real cutoffs yield exactly the same x/log x asymptotic. -/
lemma transfer_real_cutoff {f : ℕ → ℝ} {C : ℝ}
    (h : Tendsto (fun X => scale X * f X) atTop (𝓝 C)) :
    Tendsto (fun x : ℝ => Real.log x/x * f (⌊x⌋₊)) atTop (𝓝 C) := by
  have hf : Tendsto (fun x : ℝ => (⌊x⌋₊:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop
  have hh := (floor_log_ratio.mul (tendsto_nat_floor_div_atTop (R:=ℝ))).mul (h.comp tendsto_nat_floor_atTop)
  simp only [one_mul] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ), hf.eventually_gt_atTop 1] with x hx hfx
  change (Real.log x / Real.log (⌊x⌋₊:ℝ) * ((⌊x⌋₊:ℝ)/x)) *
    (Real.log (⌊x⌋₊:ℝ)/(⌊x⌋₊:ℝ) * f (⌊x⌋₊)) = _
  field_simp [ne_of_gt (Real.log_pos hfx),ne_of_gt (by linarith : (0:ℝ)<(⌊x⌋₊:ℝ)),ne_of_gt (by linarith : (0:ℝ)<x)]

/-- Actual real-cutoff version of the full progression theorem. -/
theorem exact_class_real (P : AlgebraPriors) (hE : ElliottSecondPrior) (hAP : APDensityPrior)
    {k M a : ℕ} (hk : k≠0) (hkM : k∣M) (hM : 2≤M) (ha : Reduced M a)
    (s : ℝ) (hs : 0<s) (hs2 : s<2) :
    Tendsto (fun x : ℝ => Real.log x/x * ∑ p ∈ classPrimes M a (⌊x⌋₊), (least k p:ℝ)^s)
      atTop (𝓝 (exactClassConstant k M a s)) :=
  transfer_real_cutoff (exact_every_class_mean P hE hAP hk hkM hM ha s hs hs2).2.2

/-- Actual real-cutoff version of the original theorem. -/
theorem erdos_980_real (P : AlgebraPriors) (hE : ElliottSecondPrior) (hAP : APDensityPrior)
    {k : ℕ} (hk : 2≤k) : 0<exactTotalConstant k 1 ∧
    Tendsto (fun x : ℝ => Real.log x/x * ∑ p ∈ primesLE (⌊x⌋₊), (least k p:ℝ))
      atTop (𝓝 (exactTotalConstant k 1)) := by
  obtain ⟨hp,hl⟩ := erdos_980_explicit P hE hAP hk
  exact ⟨hp,transfer_real_cutoff hl⟩

end Erd980
