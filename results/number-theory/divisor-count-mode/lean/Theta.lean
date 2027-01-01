import Bonf
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
open Filter Finset Set
open scoped BigOperators Topology
namespace DivisorMode

def theta (k j:ℕ) : ℝ := (k.descFactorial j:ℝ)/(k:ℝ)^j
def triangular (k j:ℕ) : ℝ := (j:ℝ)*((j:ℝ)-1)/(2*(k:ℝ))
lemma sum_range_real (j:ℕ) : ∑ i∈range j,(i:ℝ) = (j:ℝ)*((j:ℝ)-1)/2:=by
  induction j with
  | zero=>norm_num
  | succ j ih=>rw [sum_range_succ,ih]; push_cast; ring
lemma theta_prod {k j:ℕ} (hk:0<k) (hj:j≤k) : theta k j=∏i∈range j,(1-(i:ℝ)/(k:ℝ)):=by
  unfold theta; rw [Nat.descFactorial_eq_prod_range,Nat.cast_prod]

  have hd:∏i∈range j,(k:ℝ)=(k:ℝ)^j:=by simp
  rw [←hd,←prod_div_distrib]; apply prod_congr rfl; intro i hi
  have hki:i≤k:=le_trans (Nat.le_of_lt (mem_range.mp hi)) hj
  rw [Nat.cast_sub hki]; field_simp [show (k:ℝ)≠0 by positivity]
lemma theta_quad_bound {k:ℕ} (hk:0<k) (j:ℕ) :
    |theta k j-(1-triangular k j)|≤(j:ℝ)^4/(8*(k:ℝ)^2) := by
  have hkR:0<(k:ℝ):=by exact_mod_cast hk
  have hj0:0≤(j:ℝ):=by positivity
  have htri:0≤triangular k j:=by
    by_cases hj:j=0
    · simp [hj,triangular]
    have hj1:1≤(j:ℝ):=by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hj)
    unfold triangular; positivity
  have hsq:triangular k j^2/2≤(j:ℝ)^4/(8*(k:ℝ)^2):=by
    have H:triangular k j≤(j:ℝ)^2/(2*(k:ℝ)):=by unfold triangular; apply div_le_div_of_nonneg_right _ (by positivity); nlinarith
    have H2:=pow_le_pow_left₀ htri H 2
    calc
      _≤((j:ℝ)^2/(2*(k:ℝ)))^2/2:=by linarith
      _=_:=by field_simp [hkR.ne']; ring
  apply le_trans _ hsq
  by_cases hj:j≤k
  · have H := prodQuadError (fun i:ℕ=>(i:ℝ)/(k:ℝ)) (range j) (fun i hi=>⟨by positivity,(div_le_one hkR).mpr (by exact_mod_cast (Nat.le_of_lt (mem_range.mp hi)).trans hj)⟩)
    have hsum:∑ i∈range j,(i:ℝ)/(k:ℝ)=triangular k j:=by rw [←sum_div,sum_range_real]; unfold triangular; ring
    rw [hsum,←theta_prod hk hj] at H
    rw [abs_of_nonneg H.1]; exact H.2
  · have hlt:k<j:=by omega
    have hz:theta k j=0:=by simp [theta,Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
    have hs:1≤triangular k j:=by
      have hj1:1≤(j:ℝ):=by exact_mod_cast (show 1≤j by omega)
      have hjk:(k:ℝ)≤(j:ℝ)-1:=by
        have HH:(k:ℝ)+1≤(j:ℝ):=by exact_mod_cast Nat.succ_le_of_lt hlt
        linarith
      have hj2:2≤(j:ℝ):=by exact_mod_cast (show 2≤j by omega)
      unfold triangular; apply (le_div_iff₀ (by positivity)).mpr; nlinarith [mul_le_mul_of_nonneg_left hjk hj0]
    rw [hz]; simp only [zero_sub,neg_sub,abs_of_nonneg (sub_nonneg.mpr hs)]
    nlinarith [sq_nonneg (triangular k j-1)]
lemma theta_zero_of_lt {k j:ℕ} (h:k<j) : theta k j=0:=by simp [theta,Nat.descFactorial_eq_zero_iff_lt.mpr h]
end DivisorMode
