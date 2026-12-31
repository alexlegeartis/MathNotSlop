import Density
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Basic
noncomputable section
namespace MF
open Polynomial Finset
open scoped BigOperators

-- A scalar polynomial form of the standard two-column determinant lemma.
def lp (N : ℕ) (u : ℝ) : ℝ[X] := (1+C u*Polynomial.X)^N
def rankPoly (N : ℕ) (u b tr gr : ℝ) : ℝ[X] :=
  lp N u + C (b*tr)*Polynomial.X^1*lp (N-1) u -
  C (b^2*gr)*Polynomial.X^2*lp (N-2) u

theorem lp_coeff (N k : ℕ) (u : ℝ) (hk : k≤N) :
    (lp N u).coeff k=(N.choose k:ℝ)*u^k := by
  unfold lp
  rw [add_comm,add_pow,←lcoeff_apply,map_sum]
  simp only [lcoeff_apply,one_pow,mul_one,mul_pow,←C_pow,coeff_mul_natCast,coeff_C_mul,coeff_X_pow]
  rw [Finset.sum_eq_single k]
  · simp [mul_comm]
  · intro j hj hn; simp [show k≠j from hn.symm]
  · intro H; exact (H (Finset.mem_range.2 (by omega))).elim

theorem choose_ratio_one (N k : ℕ) (hN : 0<N) (hk : 1≤k) (hkn : k≤N) :
    ((N-1).choose (k-1):ℝ)/(N.choose k:ℝ) = (k:ℝ)/N := by
  have hh:=Nat.choose_mul (n:=N) (k:=k) (s:=1) hk
  simp only [Nat.choose_one_right] at hh
  have hc : (N.choose k:ℝ)*(k:ℝ)= (N:ℝ)*((N-1).choose (k-1):ℝ) := by exact_mod_cast hh
  have hn : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  have hc0 : (N.choose k:ℝ)≠0 := by exact_mod_cast (Nat.choose_pos hkn).ne'
  exact (div_eq_div_iff hc0 hn).2 (by linarith)

theorem twice_choose_two (N : ℕ) (hN : 1≤N) :
    (N.choose 2:ℝ)*2=(N:ℝ)*(N-1:ℝ) := by
  have hh:=Nat.choose_succ_right_eq N 1
  simp only [Nat.choose_one_right] at hh
  exact_mod_cast (by omega : N.choose 2*2=N*(N-1))

theorem choose_ratio_two (N k : ℕ) (hk : 2≤k) (hkn : k≤N) :
    ((N-2).choose (k-2):ℝ)/(N.choose k:ℝ) =
      (k:ℝ)*(k-1:ℝ)/((N:ℝ)*(N-1:ℝ)) := by
  have hh:=Nat.choose_mul (n:=N) (k:=k) (s:=2) hk
  have hc : (N.choose k:ℝ)*(k.choose 2:ℝ)= (N.choose 2:ℝ)*((N-2).choose (k-2):ℝ) := by exact_mod_cast hh
  have h1:=twice_choose_two k (by omega)
  have h2:=twice_choose_two N (by omega)
  have hn : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have hc0 : (N.choose k:ℝ)≠0 := by exact_mod_cast (Nat.choose_pos hkn).ne'
  apply (div_eq_div_iff hc0 (mul_ne_zero (by linarith) (by linarith : (N:ℝ)-1≠0))).2
  nlinarith [congrArg (fun x : ℝ => x*(N.choose k:ℝ)) h1,
    congrArg (fun x : ℝ => x*((N-2).choose (k-2):ℝ)) h2]

theorem rank_coeff_two (N k : ℕ) (hk : 2≤k) (hkn : k≤N) (u b tr gr : ℝ) :
    (rankPoly N u b tr gr).coeff k/(N.choose k:ℝ) =
      u^k + (b*tr)*((k:ℝ)/N)*u^(k-1) -
      (b^2*gr)*((k:ℝ)*(k-1:ℝ)/((N:ℝ)*(N-1:ℝ)))*u^(k-2) := by
  unfold rankPoly
  rw [coeff_sub,coeff_add,mul_assoc (C (b*tr)),coeff_C_mul,mul_assoc (C (b^2*gr)),coeff_C_mul,
      coeff_X_pow_mul',coeff_X_pow_mul']
  rw [if_pos (show 1≤k by omega),if_pos hk,lp_coeff N k u hkn,
      lp_coeff (N-1) (k-1) u (by omega), lp_coeff (N-2) (k-2) u (by omega)]
  have h1 := choose_ratio_one N k (by omega) (by omega) hkn
  have h2 := choose_ratio_two N k hk hkn
  have hc0 : (N.choose k:ℝ)≠0 := by exact_mod_cast (Nat.choose_pos hkn).ne'
  -- distribute the division over the two shifted coefficients
  calc
    _ = u^k+(b*tr)*(((N-1).choose (k-1):ℝ)/(N.choose k:ℝ))*u^(k-1)-
          (b^2*gr)*(((N-2).choose (k-2):ℝ)/(N.choose k:ℝ))*u^(k-2) := by field_simp [hc0] <;> ring
    _ = _ := by rw [h1,h2]

theorem rank_coeff_one (N : ℕ) (hN : 1≤N) (u b tr gr : ℝ) :
    (rankPoly N u b tr gr).coeff 1/(N.choose 1:ℝ) = u+b*tr/(N:ℝ) := by
  unfold rankPoly
  rw [coeff_sub,coeff_add,mul_assoc (C (b*tr)),coeff_C_mul,mul_assoc (C (b^2*gr)),coeff_C_mul,
      pow_one,coeff_X_mul,coeff_X_pow_mul',if_neg (by omega : ¬2≤1),lp_coeff N 1 u hN,
      lp_coeff (N-1) 0 u (Nat.zero_le _)]
  simp
  have hn : (N:ℝ)≠0 := by exact_mod_cast (show N≠0 by omega)
  field_simp [hn]
  <;> ring

theorem rank_coeff_zero (N : ℕ) (u b tr gr : ℝ) :
    (rankPoly N u b tr gr).coeff 0=1 := by
  unfold rankPoly
  rw [coeff_sub,coeff_add,mul_assoc (C (b*tr)),coeff_C_mul,
      mul_assoc (C (b^2*gr)),coeff_C_mul,pow_one,coeff_X_mul_zero,coeff_X_pow_mul',if_neg (by norm_num : ¬2≤0),
      lp_coeff N 0 u (Nat.zero_le _)]
  simp

-- The exact specialization of the determinant coefficients to the
-- tangent rank-two Gram data, not an assumed Taylor coefficient.
theorem rank_density {X : Type*} (N k : ℕ) (hk : k≤N) (f g : X→ℝ) (e : ℝ) (x : X) :
    (rankPoly N (1-e*f x) (2*e) (-(f x)) (1-g x)).coeff k/(N.choose k:ℝ)=F N k f g e x := by
  by_cases hk2 : 2≤k
  · rw [rank_coeff_two N k hk2 hk]
    unfold F hminus c1 c2 con evar liftF
    simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Pi.one_apply]
    ring
  · have hh : k=0 ∨ k=1 := by omega
    rcases hh with rfl|rfl
    · rw [rank_coeff_zero,F_zero]
      simp
    · rw [rank_coeff_one _ hk]
      unfold F hminus c1 c2 con evar liftF
      simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Pi.one_apply]
      norm_num
      ring

#print axioms MF.rank_density
