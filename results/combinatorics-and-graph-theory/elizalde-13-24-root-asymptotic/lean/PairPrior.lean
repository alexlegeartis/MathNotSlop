import UpperInjection
import Prior

set_option autoImplicit false
set_option maxHeartbeats 300000
noncomputable section
open Function
namespace Elizalde
local instance (p:Prop):Decidable p:=Classical.propDecidable p

/-- He, The normalised growth curve for 13-24 avoidance, WRS-P011052
v1, December 20 2026, Section 2.3 Eq. (5), exactly the independent
dyadic oriented-pair probability upper bound. Ranking 2d iid
continuous uniforms gives each of the (2d)! possible strict orderings
equal probability: coordinate permutations preserve the measure, and
ties have probability zero. The event in (5) depends only on the
ranking, and is exactly PairGood. Thus this discretization is its
literal equivalent, not the subject's full avoidance-count theorem. -/
def PairPrior : Prop :=
  ∃ C:ℝ,1≤C ∧ ∀ d:ℕ,(Bcount d:ℝ)/((d+d).factorial:ℝ)≤C^d/Real.sqrt (d.factorial:ℝ)

lemma factorial_log_lower {k:ℕ} (hk:0<k):
    (k:ℝ)*Real.log k-(k:ℝ)≤Real.log (k.factorial:ℝ):=by
  have hkR:0<(k:ℝ):=by exact_mod_cast hk
  have hfac:0<(k.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos k
  have h:=Real.pow_div_factorial_le_exp (k:ℝ) hkR.le k
  have hh:=Real.log_le_log (div_pos (pow_pos hkR k) hfac) h
  rw [Real.log_div (pow_ne_zero k hkR.ne') hfac.ne',Real.log_pow,Real.log_exp] at hh
  linarith

lemma choose_fact_le_pow (n k:ℕ):(n.choose k:ℝ)*(k.factorial:ℝ)≤(n:ℝ)^k:=by
  exact_mod_cast (show n.choose k*k.factorial≤n^k by
    rw [Nat.mul_comm,←Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow n k)

lemma choose_log_upper {n k:ℕ} (hk:0<k) (hkn:k≤n):
    Real.log (n.choose k:ℝ)≤(k:ℝ)*(1+Real.log ((n:ℝ)/(k:ℝ))):=by
  have hnR:0<(n:ℝ):=by exact_mod_cast (hk.trans_le hkn)
  have hkR:0<(k:ℝ):=by exact_mod_cast hk
  have hc:0<(n.choose k:ℝ):=by exact_mod_cast Nat.choose_pos hkn
  have hf:0<(k.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos k
  have h:=Real.log_le_log (mul_pos hc hf) (choose_fact_le_pow n k)
  rw [Real.log_mul hc.ne' hf.ne',Real.log_pow] at h
  rw [Real.log_div hnR.ne' hkR.ne']
  nlinarith [factorial_log_lower hk]

lemma choose_exp_upper {n k:ℕ} (hk:0<k) (hkn:k≤n):
    (n.choose k:ℝ)≤Real.exp ((k:ℝ)*(1+Real.log ((n:ℝ)/(k:ℝ)))):=by
  have hc:0<(n.choose k:ℝ):=by exact_mod_cast Nat.choose_pos hkn
  rw [←Real.exp_log hc]
  exact Real.exp_le_exp.mpr (choose_log_upper hk hkn)

/-- Eq. (5) and the generic factorial lower bound yield the precise
scaled count needed by the upper combinatorial injection. -/
theorem pair_scaled_bound (H:PairPrior):∃ K:ℝ,0≤K ∧ ∀ n d:ℕ,0<d→
    (n.choose (d+d):ℝ)*(Bcount d:ℝ)≤
      (n:ℝ)^(d+d)*Real.exp (K*d-(1/2)*(d:ℝ)*Real.log d):=by
  obtain ⟨C,hC,h⟩:=H
  have hCp:0<C:=by linarith
  let K:=Real.log C+1/2
  have hK:0≤K:=by have :=Real.log_nonneg hC; dsimp [K]; linarith
  refine ⟨K,hK,?_⟩
  intro n d hd
  have hf:0<(d.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos d
  have hf2:0<((d+d).factorial:ℝ):=by exact_mod_cast Nat.factorial_pos _
  have hsqrt:0<Real.sqrt (d.factorial:ℝ):=Real.sqrt_pos.mpr hf
  have hlo:Real.log (C^d/Real.sqrt (d.factorial:ℝ))≤K*d-(1/2)*(d:ℝ)*Real.log d:=by
    rw [Real.log_div (pow_ne_zero d hCp.ne') hsqrt.ne',Real.log_pow,Real.log_sqrt hf.le]
    dsimp [K]
    nlinarith [factorial_log_lower hd]
  have he:=Real.exp_le_exp.mpr hlo
  rw [Real.exp_log (div_pos (pow_pos hCp d) hsqrt)] at he
  have hb: (Bcount d:ℝ)≤((d+d).factorial:ℝ)*(C^d/Real.sqrt (d.factorial:ℝ)):=by
    have hh:=(div_le_iff₀ hf2).mp (h d)
    rwa [mul_comm] at hh
  calc
    _≤(n.choose (d+d):ℝ)*(((d+d).factorial:ℝ)*(C^d/Real.sqrt (d.factorial:ℝ))):=
      mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
    _=((n.choose (d+d):ℝ)*((d+d).factorial:ℝ))*(C^d/Real.sqrt (d.factorial:ℝ)):=by ring
    _≤(n:ℝ)^(d+d)*Real.exp (K*d-(1/2)*(d:ℝ)*Real.log d):=by
      gcongr
      exact choose_fact_le_pow n (d+d)

#print axioms factorial_log_lower
#print axioms pair_scaled_bound
end Elizalde
