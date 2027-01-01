import Stable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
open Filter Set Topology Asymptotics
noncomputable section
namespace Stevic

def W (p q : ℕ) (n : ℕ) : ℝ := Real.log (n:ℝ)^p/(n:ℝ)^q
def Big (p q : ℕ) (f : ℕ → ℝ) : Prop := f =O[atTop] W p q

theorem W_pos (p q : ℕ) : ∀ᶠ n in atTop, 0 < W p q n := by
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have hn' : 1<(n:ℝ) := by exact_mod_cast (show 1<n by omega)
  exact div_pos (pow_pos (Real.log_pos hn') _) (pow_pos (zero_lt_one.trans hn') _)

theorem log_nat_top : Tendsto (fun n : ℕ=>Real.log (n:ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem log_nat_ratio : Tendsto (fun n : ℕ=>Real.log ((n+1:ℕ):ℝ)/Real.log (n:ℝ)) atTop (𝓝 1) := by
  have H := (Real.tendsto_log_comp_add_sub_log 1).comp (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop)
  have HI := tendsto_inv_atTop_zero.comp log_nat_top
  have H' := (H.mul HI).const_add (1:ℝ)
  simp only [Function.comp_def,zero_mul,add_zero] at H'
  apply H'.congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have h : Real.log (n:ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (show 1<n by omega))).ne'
  push_cast
  field_simp [h]
  ring

theorem nat_ratio : Tendsto (fun n : ℕ=>(n:ℝ)/((n:ℝ)+1)) atTop (𝓝 1) :=
  tendsto_natCast_div_add_atTop (1:ℝ)

theorem W_ratio (p q : ℕ) : Tendsto (fun n=> W p q (n+1)/W p q n) atTop (𝓝 1) := by
  have H := (log_nat_ratio.pow p).mul (nat_ratio.pow q)
  simp only [one_pow,one_mul] at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have hn' : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hl : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  have hs : 0 < Real.log ((n+1:ℕ):ℝ) := Real.log_pos (by exact_mod_cast (show 1<n+1 by omega))
  unfold W
  push_cast
  rw [div_pow,div_pow]
  field_simp [hn'.ne',hl.ne',hs.ne',show (n:ℝ)+1 ≠0 by positivity]
  <;> ring

theorem W_tendsto (p q : ℕ) (hq : 0<q) : Tendsto (W p q) atTop (𝓝 0) := by
  have H := isLittleO_log_rpow_rpow_atTop (p:ℝ) (s:=(q:ℝ)) (by exact_mod_cast hq)
  simp only [Real.rpow_natCast] at H
  exact H.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop

theorem W_mul (p q P Q : ℕ) (n : ℕ) : W p q n * W P Q n = W (p+P) (q+Q) n := by
  simp [W,pow_add,mul_div_mul_comm]

namespace Big

theorem bound {p q : ℕ} {f : ℕ → ℝ} (h : Big p q f) :
    ∃ C>0, ∀ᶠ n in atTop, |f n| ≤ C*W p q n := by
  obtain ⟨C,hC⟩ := Asymptotics.IsBigO.bound h
  refine ⟨max C 1,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  filter_upwards [hC,W_pos p q] with n hn hp
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp] at hn
  exact hn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le)

theorem of_bound {p q : ℕ} {f : ℕ → ℝ} (C : ℝ)
    (hC : ∀ᶠ n in atTop, |f n| ≤ C*W p q n) : Big p q f := by
  apply IsBigO.of_bound C
  filter_upwards [hC,W_pos p q] with n hn hp
  rwa [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hp]

theorem congr {p q : ℕ} {f g : ℕ → ℝ} (h : Big p q f) (he : f =ᶠ[atTop] g) : Big p q g :=
  h.congr' he (EventuallyEq.rfl)

theorem const (c : ℝ) : Big 0 0 (fun _ => c) := by
  apply Big.of_bound |c|
  simp [W]

theorem weight (p q : ℕ) : Big p q (W p q) := isBigO_refl _ _

theorem add {p q : ℕ} {f g : ℕ → ℝ} (hf : Big p q f) (hg : Big p q g) :
    Big p q (fun n => f n+g n) := IsBigO.add hf hg

theorem sub {p q : ℕ} {f g : ℕ → ℝ} (hf : Big p q f) (hg : Big p q g) :
    Big p q (fun n => f n-g n) := IsBigO.sub hf hg

theorem mul {p q P Q : ℕ} {f g : ℕ → ℝ} (hf : Big p q f) (hg : Big P Q g) :
    Big (p+P) (q+Q) (fun n => f n*g n) :=
  (IsBigO.mul hf hg).congr_right (W_mul p q P Q)

theorem const_mul {p q : ℕ} {f : ℕ → ℝ} (hf : Big p q f) (c : ℝ) :
    Big p q (fun n => c*f n) := IsBigO.const_mul_left hf c

theorem neg {p q : ℕ} {f : ℕ → ℝ} (hf : Big p q f) :
    Big p q (fun n => -f n) := hf.neg_left

theorem weaken {p q P Q : ℕ} {f : ℕ → ℝ} (hf : Big p q f) (hp : p ≤ P) (hq : Q ≤ q) :
    Big P Q f := by
  apply IsBigO.trans hf
  apply IsBigO.of_bound 1
  filter_upwards [log_nat_top.eventually (eventually_ge_atTop (1:ℝ)),eventually_ge_atTop (1:ℕ),
    W_pos p q,W_pos P Q] with n hnlog hn hpos hpos'
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hpos,abs_of_pos hpos',one_mul]
  have hn' : 1≤(n:ℝ) := by exact_mod_cast hn
  unfold W
  exact div_le_div_of_nonneg_left (pow_nonneg (zero_le_one.trans hnlog) _)
    (pow_pos (zero_lt_one.trans_le hn') _) (pow_le_pow_right₀ hn' hq) |>.trans
      (div_le_div_of_nonneg_right (pow_le_pow_right₀ hnlog hp) (pow_nonneg (zero_le_one.trans hn') _))

theorem tendsto_zero {p q : ℕ} {f : ℕ → ℝ} (hf : Big p q f) (hq : 0<q) :
    Tendsto f atTop (𝓝 0) := hf.trans_tendsto (W_tendsto p q hq)

theorem stable {p q : ℕ} {e : ℕ → ℝ} {a : ℝ} (ha : 0≤a) (ha1 : a<1)
    (herr : Big p q (fun n => e (n+1)-a*e n)) : Big p q e := by
  obtain ⟨C,hC,h⟩ := herr.bound
  apply stable_weight (C:=C) ha ha1 (W_pos p q) (W_ratio p q)
  filter_upwards [h] with n hn
  have h1 := abs_add_le (e (n+1)-a*e n) (a*e n)
  rw [sub_add_cancel,abs_mul,abs_of_nonneg ha] at h1
  linarith

end Big

theorem reciprocal_big {x : ℕ → ℝ} (h : ∀ᶠ n : ℕ in atTop,(n:ℝ)/2 ≤ x n) :
    Big 0 1 (fun n=>1/x n) := by
  apply Big.of_bound 2
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with n hn hn1
  have hnp : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hxp : 0<x n := (by positivity : 0<(n:ℝ)/2).trans_le hn
  rw [abs_of_pos (one_div_pos.mpr hxp)]
  simp [W]
  rw [←one_div,←div_eq_mul_inv]
  apply (div_le_div_iff₀ hxp hnp).2
  linarith

end Stevic
