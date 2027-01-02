import Differential
import Mathlib.Algebra.Polynomial.RingDivision

noncomputable section
open Set Polynomial
open scoped Polynomial
namespace HB

def poly3 (K : Type*) [Ring K] : K[X] :=
  Polynomial.X*(Polynomial.X-1)*(Polynomial.X-2)
theorem poly3_fact (K : Type*) [Ring K] : poly3 K=
    Polynomial.X*(Polynomial.X-Polynomial.C (1:K))*(Polynomial.X-Polynomial.C (2:K)) := by
  simp only [poly3,C_1,C_ofNat]
theorem poly3_monic (K : Type*) [Ring K] [Nontrivial K] : (poly3 K).Monic := by
  rw [poly3_fact]
  exact (monic_X.mul (monic_X_sub_C 1)).mul (monic_X_sub_C 2)

theorem base_repr : baseDiff=algebraMap ℚ[X] RF 1 / algebraMap ℚ[X] RF (poly3 ℚ) := by
  unfold baseDiff F poly3
  simp only [map_one,map_mul,map_sub,map_ofNat,RatFunc.algebraMap_X]

-- Normalization via numerator divisibility and comparison of monic leading
-- coefficients, independent of concrete gcd/DecidableEq implementation.
theorem base_mul : baseDiff.num * poly3 ℚ=baseDiff.denom := by
  simpa only [one_mul] using (RatFunc.num_mul_eq_mul_denom_iff (poly3_monic ℚ).ne_zero).mpr base_repr

theorem base_num : baseDiff.num=1 := by
  have hd : baseDiff.num∣(1:ℚ[X]) := by
    rw [base_repr]
    exact RatFunc.num_div_dvd 1 (poly3_monic ℚ).ne_zero
  have hu : IsUnit baseDiff.num := isUnit_of_dvd_one hd
  obtain ⟨c,hc⟩ := natDegree_eq_zero.mp (natDegree_eq_zero_of_isUnit hu)
  have he := congrArg Polynomial.leadingCoeff base_mul
  rw [leadingCoeff_mul_monic (poly3_monic ℚ),(RatFunc.monic_denom baseDiff).leadingCoeff,←hc,leadingCoeff_C] at he
  rw [←hc,he,C_1]

theorem base_den : baseDiff.denom=poly3 ℚ := by
  simpa only [base_num,one_mul] using base_mul.symm

theorem base_numC : numC baseDiff=1 := by simp [numC,base_num]
theorem base_denC : denC baseDiff=poly3 ℂ := by simp [denC,base_den,poly3]

theorem base_nonzero : baseDiff≠0 := by
  intro h
  have hh := base_num
  norm_num [h] at hh

theorem poly3_degree : (poly3 ℚ).natDegree=3 := by
  rw [poly3_fact, (monic_X.mul (monic_X_sub_C (1:ℚ))).natDegree_mul (monic_X_sub_C (2:ℚ)),
      monic_X.natDegree_mul (monic_X_sub_C (1:ℚ))]
  simp only [natDegree_X,natDegree_X_sub_C]

theorem poly3_mult (z : ℂ) : (poly3 ℂ).rootMultiplicity z =
    (if z=0 then 1 else 0)+(if z=1 then 1 else 0)+(if z=2 then 1 else 0) := by
  classical
  rw [poly3_fact,rootMultiplicity_mul (((monic_X.mul (monic_X_sub_C (1:ℂ))).mul (monic_X_sub_C (2:ℂ))).ne_zero),
    rootMultiplicity_mul ((monic_X.mul (monic_X_sub_C (1:ℂ))).ne_zero)]
  rw [rootMultiplicity_X_sub_C,rootMultiplicity_X_sub_C]
  have hX : (Polynomial.X : ℂ[X]).rootMultiplicity z = (if z=0 then 1 else 0) := by
    simpa using (rootMultiplicity_X_sub_C (x:=z) (y:=0))
  rw [hX]

theorem base_ord_some (z : ℂ) :
    diffOrd baseDiff (some z)=if z=0 ∨ z=1 ∨ z=2 then -1 else 0 := by
  classical
  rw [diffOrd,coefOrd,base_numC,base_denC,poly3_mult]
  have hone : (1:ℂ[X]).rootMultiplicity z=0 := by simpa using (rootMultiplicity_C (1:ℂ) z)
  rw [hone]
  simp only [Option.some_ne_none,if_false]
  rcases eq_or_ne z 0 with rfl|h0
  · norm_num
  rcases eq_or_ne z 1 with rfl|h1
  · norm_num
  rcases eq_or_ne z 2 with rfl|h2
  · norm_num
  simp [h0,h1,h2,Polynomial.rootMultiplicity_C]

theorem base_ord_none : diffOrd baseDiff none=1 := by
  simp [diffOrd,coefOrd,base_num,base_den,poly3_degree]

theorem base_res0 : res baseDiff (some 0)=1/2 := by
  norm_num [res,base_numC,base_denC,poly3,Polynomial.derivative_mul,Polynomial.derivative_sub]

theorem base_res1 : res baseDiff (some 1)= -1 := by
  norm_num [res,base_numC,base_denC,poly3,Polynomial.derivative_mul,Polynomial.derivative_sub]

theorem base_res2 : res baseDiff (some 2)=1/2 := by
  norm_num [res,base_numC,base_denC,poly3,Polynomial.derivative_mul,Polynomial.derivative_sub]

theorem checked_baseData : baseData :=
  ⟨base_nonzero,base_ord_some,base_ord_none,base_res0,base_res1,base_res2⟩

theorem pull_base (f : RF) :
    rd f * (Polynomial.eval₂ (algebraMap ℚ RF) f baseDiff.num /
             Polynomial.eval₂ (algebraMap ℚ RF) f baseDiff.denom) = om f := by
  rw [base_num,base_den]
  simp [poly3,om,F,Polynomial.eval₂_mul,Polynomial.eval₂_sub,div_eq_mul_inv]
end HB
