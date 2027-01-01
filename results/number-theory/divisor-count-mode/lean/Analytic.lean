import Model
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section
open Filter Finset Set Metric
open scoped BigOperators Topology Real ENNReal
namespace DivisorMode

def tc (H:ℂ→ℂ) (j:ℕ) : ℂ := iteratedDeriv j H 0/(j.factorial:ℂ)

-- Local Cauchy estimate, adapted from the pinned Mathlib
-- Mathlib/Analysis/Complex/Liouville.lean (Apache-2.0, mathlib contributors),
-- norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le. This avoids importing
-- the uncached Liouville module; uses only the cached CauchyIntegral lemmas.
lemma cauchy_coeff {H:ℂ→ℂ} (hH:Differentiable ℂ H) (n:ℕ) {R C:ℝ} (hR:0<R)
    (hC:∀ z:ℂ,‖z‖=R→‖H z‖≤C) : ‖tc H n‖≤C/R^n:=by
  have hp (z:ℂ) (hz:z∈sphere (0:ℂ) R) : ‖(z-0)⁻¹ ^ (n + 1) • H z‖ ≤ C / (R ^ n * R) := by
    have hz':‖z‖=R:=by simpa [mem_sphere_iff_norm] using hz
    simpa [norm_smul,norm_pow,norm_inv,←div_eq_inv_mul,hz',sub_zero] using!
      (div_le_div_iff_of_pos_right (mul_pos (pow_pos hR n) hR)).2 (hC z hz')
  have hD : DiffContOnCl ℂ H (ball (0:ℂ) R):=hH.differentiableOn.diffContOnCl
  have hq : iteratedDeriv n H 0 = n.factorial • (2 * Real.pi * Complex.I)⁻¹ •
      ∮ z in C(0,R), (z-0)⁻¹ ^ (n+1) • H z := by
    have : (2 * (Real.pi:ℂ) * Complex.I / n.factorial) ≠ 0 := by simp [Nat.factorial_ne_zero,Real.pi_ne_zero]
    rw [← inv_smul_smul₀ this (iteratedDeriv n H 0), inv_div, div_eq_inv_mul, mul_comm,
      ← nsmul_eq_mul, smul_assoc]
    have Hci:=DiffContOnCl.circleIntegral_one_div_sub_center_pow_smul hR n hD
    simp only [smul_eq_mul,inv_pow,sub_zero,one_div] at Hci ⊢
    rw [Hci]
  have HH : ‖iteratedDeriv n H 0‖≤(n.factorial:ℝ)*C/R^n:=by
    calc
      _ = ‖n.factorial • (2 * Real.pi * Complex.I)⁻¹ • ∮ z in C(0,R), (z-0)⁻¹ ^ (n+1) • H z‖:=by rw [hq]
      _ ≤ n.factorial * (R * (C / (R ^ (n+1)))) := by
        rw [RCLike.norm_nsmul (K:=ℂ),nsmul_eq_mul,mul_le_mul_iff_right₀ (by positivity)]
        exact circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR.le hp
      _ = _ := by rw [pow_succ]; field_simp [hR.ne',pow_ne_zero n hR.ne'] <;> ring
  unfold tc; rw [norm_div,Complex.norm_natCast]; apply (div_le_iff₀ (by positivity : 0<(n.factorial:ℝ))).mpr
  calc
    _≤(n.factorial:ℝ)*C/R^n:=HH
    _=_:=by ring

-- Taylor expansion adapted locally from Mathlib/Analysis/Complex/TaylorSeries.lean
-- (Apache-2.0 mathlib contributors), hasSum_taylorSeries_of_entire.
lemma entire_taylor {H:ℂ→ℂ} (hH:Differentiable ℂ H) (z:ℂ) : HasSum (fun j:ℕ=>tc H j*z^j) (H z):=by
  have Hz:z∈Metric.eball (0:ℂ) ∞:=Metric.mem_eball.mpr (edist_lt_top ..)
  have Hs:=(hH.hasFPowerSeriesOnBall 0 (R:=1) (by norm_num)).hasSum_iteratedFDeriv Hz
  simp only [zero_add] at Hs
  have HE : (fun j:ℕ=>tc H j*z^j)=(fun n:ℕ=>(n.factorial:ℂ)⁻¹ • iteratedFDeriv ℂ n H 0 (fun _=>z)):=by
    funext j
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]
    simp [tc,div_eq_mul_inv,smul_eq_mul]; ring
  rw [HE]; exact Hs

lemma tc_sub {H G:ℂ→ℂ} (hH:Differentiable ℂ H) (hG:Differentiable ℂ G) (j:ℕ) :
    tc (fun z=>H z-G z) j=tc H j-tc G j:=by
  unfold tc; change iteratedDeriv j (H-G) 0 / _ = _; rw [iteratedDeriv_sub hH.contDiff.contDiffAt hG.contDiff.contDiffAt]; ring
lemma tc_const_mul {H:ℂ→ℂ} (hH:Differentiable ℂ H) (c:ℂ) (j:ℕ) :
    tc (fun z=>c*H z) j=c*tc H j:=by
  unfold tc; rw [iteratedDeriv_const_mul_field c H]; ring

lemma tc_exp (a:ℂ) (j:ℕ):tc (fun z=>Complex.exp (a*z)) j=a^j/(j.factorial:ℂ):=by
  have H (n:ℕ):iteratedDeriv n (fun z=>Complex.exp (a*z))=(fun z=>a^n*Complex.exp (a*z)):=by
    induction n with
    | zero=>simp
    | succ n ih=>rw [iteratedDeriv_succ,ih]; funext z; have hd:=((hasDerivAt_id z).const_mul a).cexp.const_mul (a^n)
                 simp only [id_eq,mul_one] at hd
                 rw [hd.deriv]; ring
  unfold tc; rw [H]; simp

lemma tc_mul {H G:ℂ→ℂ} (hH:Differentiable ℂ H) (hG:Differentiable ℂ G) (k:ℕ) :
    tc (fun z=>H z*G z) k=∑ j∈range (k+1),tc H j*tc G (k-j):=by
  unfold tc; change iteratedDeriv k (H*G) 0 / _ = _; rw [iteratedDeriv_mul hH.contDiff.contDiffAt hG.contDiff.contDiffAt,Finset.sum_div]
  apply sum_congr rfl; intro j hj
  have hjk:j≤k:=by have:=mem_range.mp hj;omega
  have he:((k.choose j:ℕ):ℂ)*(j.factorial:ℂ)*((k-j).factorial:ℂ)=(k.factorial:ℂ):=by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j),Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k-j))]
  linear_combination iteratedDeriv j H 0*iteratedDeriv (k-j) G 0*he
end DivisorMode
