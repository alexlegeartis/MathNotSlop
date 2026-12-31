import Common
noncomputable section
namespace MF
open MeasureTheory Set
variable {d : ℕ} {μ : Measure (sphere d)} [IsProbabilityMeasure μ]

def rawW {X : Type*} [MeasurableSpace X] (μ : Measure X) (κ : ℝ) (H D : X→ℝ) := κ*Wfun μ H D
def rawDual {X : Type*} [MeasurableSpace X] (μ : Measure X) (κ m : ℝ) (H : X→ℝ) := κ*dualfun μ m H
def rawA {X : Type*} [MeasurableSpace X] (μ : Measure X) (n κ m p : ℝ) (H D : X→ℝ) := n*κ*Ofun μ m p H D
def rawG (μ : Measure (sphere d)) (n κ m p : ℝ) (H D : sphere d→ℝ) := n*κ*Gfun μ m p H D

theorem Gvalue_nonneg (reg : SupportRegularity) {H D Q : sphere d→ℝ} (hH : PosBound H) (hD : PosBound D)
    (hQ : AdmissibleSupport Q) (m p : ℝ) : 0≤Gvalue μ m p H D Q := by
  have hq := (reg d Q hQ).1
  unfold Gvalue
  exact mul_nonneg (((hq.rpow p).mul (hH.rpow (1-p))).mul hD |>.mean_pos (μ:=μ)).le
    (Real.rpow_nonneg ((hq.rpow (-m)).mean_pos (μ:=μ)).le _)
theorem Gfun_nonneg (reg : SupportRegularity) {H D : sphere d→ℝ} (hH : PosBound H) (hD : PosBound D)
    (m p : ℝ) : 0≤Gfun μ m p H D := by
  unfold Gfun
  apply le_csInf
  · exact ⟨Gvalue μ m p H D (fun _=>1),fun _=>1,ball_admissible d,rfl⟩
  · rintro x ⟨Q,hQ,rfl⟩
    exact Gvalue_nonneg reg hH hD hQ m p
theorem unnormalize_S {H D : sphere d→ℝ} {κ m : ℝ} (hκ : 0<κ)
    (h : 1<Wfun μ H D*dualfun μ m H) :
    κ^2<rawW μ κ H D*rawDual μ κ m H := by
  unfold rawW rawDual
  nlinarith [mul_lt_mul_of_pos_left h (sq_pos_of_pos hκ)]
theorem unnormalize_G (reg : SupportRegularity) {H D : sphere d→ℝ} (hH : PosBound H) (hD : PosBound D)
    {n κ m p : ℝ} (hn : 0<n) (hκ : 0<κ)
    (h : (Wfun μ H D)^(m-p)<(Gfun μ m p H D)^m) :
    n^m*κ^p*(rawW μ κ H D)^(m-p)<(rawG μ n κ m p H D)^m := by
  unfold rawW rawG
  rw [Real.mul_rpow hκ.le (Wfun_pos hH hD).le,Real.mul_rpow (mul_nonneg hn.le hκ.le) (Gfun_nonneg reg hH hD m p),
    Real.mul_rpow hn.le hκ.le]
  have hh := Real.rpow_add hκ p (m-p)
  rw [show p+(m-p)=m by ring] at hh
  rw [show n^m*κ^p*(κ^(m-p)*(Wfun μ H D)^(m-p))=(n^m*(κ^p*κ^(m-p)))*(Wfun μ H D)^(m-p) by ring,←hh]
  exact mul_lt_mul_of_pos_left h (mul_pos (Real.rpow_pos_of_pos hn _) (Real.rpow_pos_of_pos hκ _))
theorem unnormalize_A {H D : sphere d→ℝ} (hH : PosBound H) (hD : PosBound D)
    {n κ m p : ℝ} (hn : 0<n) (hκ : 0<κ)
    (h : (Wfun μ H D)^(m-p)<(Ofun μ m p H D)^(m+p)) :
    n^(m+p)*κ^(2*p)*(rawW μ κ H D)^(m-p)<(rawA μ n κ m p H D)^(m+p) := by
  unfold rawW rawA
  rw [Real.mul_rpow hκ.le (Wfun_pos hH hD).le,Real.mul_rpow (mul_nonneg hn.le hκ.le) (Ofun_pos hH hD m p).le,
    Real.mul_rpow hn.le hκ.le]
  have hh := Real.rpow_add hκ (2*p) (m-p)
  rw [show 2*p+(m-p)=m+p by ring] at hh
  rw [show n^(m+p)*κ^(2*p)*(κ^(m-p)*(Wfun μ H D)^(m-p))=(n^(m+p)*(κ^(2*p)*κ^(m-p)))*(Wfun μ H D)^(m-p) by ring,←hh]
  exact mul_lt_mul_of_pos_left h (mul_pos (Real.rpow_pos_of_pos hn _) (Real.rpow_pos_of_pos hκ _))

#print axioms MF.unnormalize_A
#print axioms MF.unnormalize_G
#print axioms MF.unnormalize_S
