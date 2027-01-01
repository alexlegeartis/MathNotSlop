import Radii
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
open Set Filter Finset Polynomial
open scoped ENNReal NNReal Topology
namespace Bourhim
noncomputable section

lemma geometric_sum_bound {q : ℝ} (hq : 0≤q) (hq' : q<1) (n : ℕ) :
    (∑ k∈range (n+1),q^k)≤(1-q)⁻¹ := by
  have hs := hasSum_geometric_of_lt_one hq hq'
  rw [← hs.tsum_eq]
  exact hs.summable.sum_le_tsum _ (fun k _=>pow_nonneg hq _)

lemma eventually_const_le_exp (C : ℝ) {a : ℝ} (ha : 0<a) :
    ∀ᶠ n : ℕ in atTop,C≤Real.exp (a*n) := by
  have h := (tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_exp_iff.mpr ha)).eventually
    (eventually_ge_atTop C)
  simpa only [← Real.exp_nat_mul,mul_comm] using h

namespace Weights
variable (W : Weights)
lemma global_bound (x : H) {R t v C : ℝ}
    (hR : 0≤R) (ht : 0<t) (hv : R<v) (hC : 0<C)
    (hpower : ∀ l,‖W.S^l‖≤C*v^l) {n : ℕ} (hpeak : t^n<W.beta n)
    (z : ℂ) (hz : ‖z‖≤R) :
    ‖(polyPart (W.coef x) n).eval z‖≤
      (‖x‖*C*(1-R/v)⁻¹)*(v/t)^n := by
  have hv0 := hR.trans_lt hv
  have hq : 0≤R/v := div_nonneg hR hv0.le
  have hq' : R/v<1 := (div_lt_one hv0).mpr hv
  rw [eval_partial]
  refine (norm_sum_le _ _).trans ?_
  have hpt (k : ℕ) (hk : k∈range (n+1)) :
      ‖W.coef x k*z^k‖≤(‖x‖*C*(v/t)^n)*(R/v)^k := by
    have hβ := W.beta_pos k
    have hkn : k≤n := by have := mem_range.mp hk; omega
    have hratio := (W.ratio_le_norm (n-k) k).trans (hpower (n-k))
    rw [Nat.add_sub_of_le hkn] at hratio
    have hb : 1/W.beta k≤C*v^(n-k)/t^n := by
      apply (le_div_iff₀ (pow_pos ht _)).mpr
      calc
        _ ≤ 1/W.beta k*W.beta n := mul_le_mul_of_nonneg_left hpeak.le (by positivity)
        _ = W.beta n/W.beta k := by ring
        _ ≤ _ := hratio
    have hcoef : ‖W.coef x k‖≤‖x‖*(C*v^(n-k)/t^n) := by
      rw [coef,norm_div,Complex.norm_real,Real.norm_of_nonneg (W.beta_pos _).le,div_eq_mul_inv]
      exact mul_le_mul (coord_le x k) (by rwa [← one_div]) (by positivity) (norm_nonneg _)
    rw [norm_mul,norm_pow]
    refine (mul_le_mul hcoef (pow_le_pow_left₀ (norm_nonneg _) hz k) (by positivity) (by positivity)).trans ?_
    apply le_of_eq
    rw [div_pow,div_pow]
    have hpow : v^(n-k)*v^k=v^n := by rw [← pow_add,Nat.sub_add_cancel hkn]
    field_simp [hv0.ne',ht.ne']
    rw [← hpow]
    ring
  calc
    _ ≤ ∑ k∈range (n+1),(‖x‖*C*(v/t)^n)*(R/v)^k :=
      Finset.sum_le_sum hpt
    _ = (‖x‖*C*(v/t)^n)*∑ k∈range (n+1),(R/v)^k := by rw [mul_sum]
    _ ≤ (‖x‖*C*(v/t)^n)*(1-R/v)⁻¹ :=
      mul_le_mul_of_nonneg_left (geometric_sum_bound hq hq' n) (by positivity)
    _ = _ := by ring

lemma local_bound (x : H) {n : ℕ} {a t M : ℝ} (ha : 0≤a) (ht : 0<t)
    (hM : 0≤M) (hp : t^n<W.beta n) (z : ℂ) (hz : ‖z‖≤a)
    (y : H) (hy : ‖y‖≤M) (h : W.minus z y=x) :
    ‖(polyPart (W.coef x) n).eval z‖≤(M*a)*(a/t)^n := by
  have H := congrArg norm (W.coordinate x y h n)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (W.beta_pos _).le,
    norm_neg,norm_mul,norm_pow] at H
  have hb : ‖(polyPart (W.coef x) n).eval z‖≤a^(n+1)*M/t^n := by
    apply (le_div_iff₀ (pow_pos ht _)).mpr
    calc
      _ ≤ ‖(polyPart (W.coef x) n).eval z‖*W.beta n :=
        mul_le_mul_of_nonneg_left hp.le (norm_nonneg _)
      _ = ‖z‖^(n+1)*‖y n‖ := by rw [mul_comm,H]
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz _) ((coord_le y n).trans hy)
        (norm_nonneg _) (by positivity)
  refine hb.trans (le_of_eq ?_)
  rw [pow_succ,div_pow]
  ring

end Weights
end
end Bourhim
