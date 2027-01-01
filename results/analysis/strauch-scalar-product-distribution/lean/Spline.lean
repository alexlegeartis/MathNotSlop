import Simplex

open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Strauch
noncomputable section

def mono {s : ℕ} (d : Fin s→ℕ) (z : Fin s→ℝ) : ℝ := ∏ i, z i ^ d i
def coef {s : ℕ} (k : Fin s→ℕ) (J : Finset (Fin s)) (d : Fin s→ℕ) : ℝ :=
  ∏ i, (-1:ℝ)^(d i) * (if i ∈ J then 1 else ((k i).choose (d i) : ℝ))
def dirichletCoeff {s : ℕ} (d : Fin s→ℕ) : ℝ :=
  (∏ i, ((d i).factorial : ℝ)) / ((s + ∑ i, d i).factorial : ℝ)
def monomialValue {s : ℕ} (d : Fin s→ℕ) (x : ℝ) :=
  dirichletCoeff d * (max x 0)^(s + ∑ i, d i)

/-- The classical volume-normalized Dirichlet integral (DLMF 5.14.1):
    integer exponents, uniform dilation, boundary faces of zero volume. -/
def DirichletIntegral : Prop :=
  ∀ (s : ℕ) (d : Fin s→ℕ) (x : ℝ), 0 < s → 0 < x →
    (∫ z in simpDomain s x, mono d z) = monomialValue d x

def spline {s : ℕ} (k : Fin s→ℕ) (x : ℝ) : ℝ :=
  ∑ J ∈ (Finset.univ : Finset (Fin s)).powerset, (-1:ℝ)^J.card *
    ∑ d ∈ Fintype.piFinset (degrees k J), coef k J d * monomialValue d (x-J.card)

theorem mono_cont {s : ℕ} (d : Fin s→ℕ) : Continuous (mono d) := by
  unfold mono; fun_prop

theorem simp_empty {s : ℕ} (x : ℝ) (hx : x ≤ 0) : simpDomain s x = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro z hz
  have hh : 0 ≤ total s z := Finset.sum_nonneg fun i _ => (hz.1 i).le
  linarith [hz.2]

theorem mono_integral (P : DirichletIntegral) (s : ℕ) (hs : 0 < s)
    (d : Fin s→ℕ) (x : ℝ) :
    (∫ z in simpDomain s x, mono d z) = monomialValue d x := by
  by_cases hx : 0 < x
  · exact P s d x hs hx
  · rw [simp_empty x (not_lt.mp hx),setIntegral_empty,monomialValue,max_eq_right (not_lt.mp hx)]
    have hn : s+∑ i, d i ≠ 0 := by omega
    rw [zero_pow hn,mul_zero]

theorem coef_prod {s : ℕ} (k : Fin s→ℕ) (J : Finset (Fin s)) (d : Fin s→ℕ) :
    coef k J d = (-1:ℝ)^(∑ i, d i) * ∏ i, (if i∈J then 1 else ((k i).choose (d i) : ℝ)) := by
  unfold coef
  rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]

theorem term_eq {s : ℕ} (k : Fin s→ℕ) (J : Finset (Fin s)) (d : Fin s→ℕ) (z : Fin s→ℝ) :
    (∏ i, term k J z i (d i)) = coef k J d * mono d z := by
  unfold term coef mono
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  rw [← neg_one_mul (z i),mul_pow]
  ring

theorem shifted_formula {s : ℕ} (P : DirichletIntegral) (hs : 0 < s)
    (k : Fin s→ℕ) (J : Finset (Fin s)) (x : ℝ) :
    (∫ z in simpDomain s (x-J.card), poly k (z+shift J)) =
      ∑ d ∈ Fintype.piFinset (degrees k J), coef k J d * monomialValue d (x-J.card) := by
  have heq : (fun z => poly k (z+shift J)) =
      fun z => ∑ d ∈ Fintype.piFinset (degrees k J), coef k J d * mono d z := by
    funext z
    unfold poly
    have hh := shifted_prod k J z
    change (∏ i, (1 - (z i+if i∈J then 1 else 0))^k i) =
      ∑ d ∈ Fintype.piFinset (degrees k J), coef k J d * mono d z
    rw [hh]
    exact Finset.sum_congr rfl (fun d _ => term_eq k J d z)
  have hi (d : Fin s→ℕ) : IntegrableOn (fun z => coef k J d * mono d z)
      (simpDomain s (x-J.card)) volume := by
    exact integrable_simp_of_cont _ (continuous_const.mul (mono_cont d)) _
  rw [heq,integral_finset_sum _ (fun d _ => hi d)]
  apply Finset.sum_congr rfl
  intro d hd
  rw [integral_const_mul,mono_integral P s hs]

theorem spline_exact {s : ℕ} (P : DirichletIntegral) (hs : 0 < s)
    (k : Fin s→ℕ) (x : ℝ) :
    (∫ z in cubeCut s x, poly k z) = spline k x := by
  rw [← integral_indicator (cubeCut_meas s x),indicator_ie k x,
    integral_finset_sum _ (fun J _ =>
      (((integrable_simp_of_cont _ (poly_cont k) x).mono_set Set.inter_subset_left).integrable_indicator
        ((simpDomain_meas s x).inter (viol_meas J))).const_mul _)]
  unfold spline
  apply Finset.sum_congr rfl
  intro J hJ
  rw [integral_const_mul,integral_indicator ((simpDomain_meas s x).inter (viol_meas J)),
    shift_integral J x (poly k),shifted_formula P hs]

theorem spline_nonneg {s : ℕ} (P : DirichletIntegral) (hs : 0 < s) (k : Fin s→ℕ) (x : ℝ) :
    0 ≤ spline k x := by
  rw [← spline_exact P hs k x]
  apply setIntegral_nonneg (cubeCut_meas s x)
  intro z hz
  exact Finset.prod_nonneg fun i _ => pow_nonneg (sub_nonneg.mpr (hz.1 i).2) _

theorem spline_cont {s : ℕ} (k : Fin s→ℕ) : Continuous (spline k) := by
  unfold spline monomialValue
  fun_prop

end
end Strauch
