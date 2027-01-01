import Scale
import Mathlib.Analysis.Real.Pi.Bounds
import Pair

noncomputable section
open Filter Finset
open scoped BigOperators Topology
namespace Lauritzen

def trigC : ℝ := 2 / Real.pi^2
lemma trigC_pos : 0<trigC := by unfold trigC; positivity
lemma trig_quadratic {u:ℝ} (hu:|u|≤Real.pi) : trigC*u^2≤1-Real.cos u := by
  have H := Real.cos_le_one_sub_mul_cos_sq hu
  unfold trigC; linarith

lemma phase_central {q:ℝ} (hq:0≤q) {h n:ℕ} (u:ℝ) (hu:|u| *(n:ℝ)≤1) :
    trigC*moment 2 q h n*u^2≤phaseLoss q h n u := by
  unfold moment phaseLoss
  rw [mul_comm trigC,sum_mul,sum_mul]
  apply sum_le_sum; intro i hi
  have Hi : ((i+1:ℕ):ℝ)≤(n:ℝ) := by exact_mod_cast (show i+1≤n from (mem_Ico.mp hi).2)
  have huv : |(((i+1:ℕ):ℝ)*u)|≤Real.pi := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤((i+1:ℕ):ℝ))]
    calc
      _≤(n:ℝ)* |u|:=mul_le_mul_of_nonneg_right Hi (abs_nonneg _)
      _≤1:=by linarith
      _≤Real.pi:=by linarith [Real.pi_gt_three]
  have H:=mul_le_mul_of_nonneg_left (trig_quadratic huv) (pow_nonneg hq (i+1))
  convert H using 1 <;> ring
lemma phase_prefix_le {q:ℝ} (hq:0≤q) {h m n:ℕ} (hm:m≤n) (u:ℝ) :
    phaseLoss q h m u≤phaseLoss q h n u := by
  unfold phaseLoss
  exact sum_le_sum_of_subset_of_nonneg (fun i hi=>mem_Ico.mpr ⟨(mem_Ico.mp hi).1,(mem_Ico.mp hi).2.trans_le hm⟩)
    (fun i _ _=>mul_nonneg (pow_nonneg hq _) (sub_nonneg.mpr (Real.cos_le_one _)))

-- A common central Gaussian bound, valid for q≤1 and q≥1 with one constant.
lemma phase_effective_central {q:ℝ} (hq:0≤q) {h n:ℕ} (hh:h≤effective q n/2) (hm:0<effective q n)
    (u:ℝ) (hu:|u| *(effective q n:ℝ)≤1) :
    (trigC/2048)*moment 2 q h n*u^2≤phaseLoss q h n u := by
  let m:=effective q n
  by_cases hq1:q≤1
  · have Hlower : ((m:ℝ)^3/16)≤moment 2 q h m:=by
      have H:=EffectiveBlock.lower h m m hh le_rfl q (1/2) hq (by norm_num) (fun j hj=>effective_weight hq hj)
      unfold moment; nlinarith
    have Hupper := (smallq_upper hq hq1 (h:=h) hm).1
    have Hrel : moment 2 q h n/2048≤moment 2 q h m := by change moment 2 q h n≤128*(m:ℝ)^3 at Hupper; linarith
    calc
      _≤trigC*moment 2 q h m*u^2:=by
        nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Hrel trigC_pos.le) (sq_nonneg u)]
      _≤phaseLoss q h m u:=phase_central hq _ hu
      _≤_:=phase_prefix_le hq (effective_le q n) _
  · have he:m=n:=effective_eq (by linarith) n
    have hu':|u| *(n:ℝ)≤1:=by exact he ▸ hu
    have H:=phase_central hq (h:=h) u hu'
    exact (by nlinarith [mul_nonneg (moment_nonneg 2 hq h n) (sq_nonneg u),mul_nonneg trigC_pos.le (mul_nonneg (moment_nonneg 2 hq h n) (sq_nonneg u))] :
      (trigC/2048)*moment 2 q h n*u^2≤trigC*moment 2 q h n*u^2).trans H

-- The two last frequencies are consecutive and hence prevent any remote
-- secondary peak even when q is arbitrarily large.
lemma phase_lastpair {q:ℝ} (hq:1≤q) {h n:ℕ} (hn:h+2≤n) (u:ℝ) (hu:|u|≤Real.pi) :
    (trigC/2)*q^(n-1)*u^2≤phaseLoss q h n u := by
  have hq0:0≤q:=by linarith
  have H:=LastPair.pair_scaled (n:ℝ) u (q^(n-1)) trigC (pow_nonneg hq0 _) (trig_quadratic hu)
  let s : Finset ℕ := {n-1,n-2}
  have hsub:s⊆Ico h n:=by
    intro j hj; have Hj:=mem_insert.mp hj; rcases Hj with rfl|hj
    · exact mem_Ico.mpr ⟨by omega,by omega⟩
    · rw [mem_singleton] at hj; subst j; exact mem_Ico.mpr ⟨by omega,by omega⟩
  have hne:n-1≠n-2:=by omega
  have Hs : ∑ i∈s,q^(i+1)*(1-Real.cos (((i+1:ℕ):ℝ)*u)) =
      q^n*(1-Real.cos ((n:ℝ)*u))+q^(n-1)*(1-Real.cos (((n:ℝ)-1)*u)) := by
    unfold s; rw [sum_insert (notMem_singleton.mpr hne),sum_singleton,show n-1+1=n by omega,show n-2+1=n-1 by omega,Nat.cast_sub (by omega : 1≤n),Nat.cast_one]
  have Hq:=pow_le_pow_right₀ hq (show n-1≤n by omega)
  calc
    _≤q^(n-1)*((1-Real.cos ((n:ℝ)*u))+(1-Real.cos (((n:ℝ)-1)*u))) := H
    _ ≤ q^n*(1-Real.cos ((n:ℝ)*u))+q^(n-1)*(1-Real.cos (((n:ℝ)-1)*u)) := by
      rw [mul_add]; gcongr; exact sub_nonneg.mpr (Real.cos_le_one _)
    _ = _ := Hs.symm
    _≤_ := sum_le_sum_of_subset_of_nonneg hsub (fun i _ _=>mul_nonneg (pow_nonneg hq0 _) (sub_nonneg.mpr (Real.cos_le_one _)))

end Lauritzen
