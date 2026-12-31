import FiniteSlope
import Mathlib.Topology.Algebra.Polynomial
import PowerGap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
namespace BN
open Polynomial Set MeasureTheory
open scoped Interval

noncomputable def energy (p : Nat) (P : Polynomial ℝ) (x : ℝ) : ℝ :=
    |P.derivative.eval x|^p

theorem energy_cont (p : Nat) (P : Polynomial ℝ) :
    Continuous (energy p P) := by
  unfold energy
  exact (P.derivative.continuous.abs).pow p

theorem energy_integrable (p : Nat) (P : Polynomial ℝ) (a b : ℝ) :
    IntervalIntegrable (energy p P) volume a b :=
  (energy_cont p P).intervalIntegrable _ _

theorem degree11_integral_reverse :
    (∫ x in leftI..rightI, energy pWitness (T 11) x) <
      ∫ x in leftI..rightI, energy pWitness P11 x := by
  have hlo := I_order.1
  have hmid := I_order.2.1
  have hhi := I_order.2.2
  have hIR : leftI≤rightI := hlo.trans ((le_of_lt hmid).trans hhi)
  have hW : x1-x0=(1/100000000 : ℝ) := by unfold x1; ring
  have hI : rightI-leftI≤2 := by linarith [leftI_bounds.1,rightI_bounds.2]
  have hupper : (∫ x in leftI..rightI, energy pWitness (T 11) x) ≤
      (rightI-leftI)*upperSlope^pWitness := by
    calc
      _ ≤ ∫ _ in leftI..rightI, upperSlope^pWitness := by
        apply intervalIntegral.integral_mono_on hIR
          (energy_integrable pWitness (T 11) _ _) (continuous_const.intervalIntegrable _ _)
        intro x hx
        unfold energy
        exact pow_le_pow_left₀ (abs_nonneg _)
          (T11_deriv_upper x hx) _
      _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul]
  have hlower : (x1-x0)*lowerSlope^pWitness ≤ ∫ x in x0..x1, energy pWitness P11 x := by
    calc
      _ = ∫ _ in x0..x1, lowerSlope^pWitness := by rw [intervalIntegral.integral_const,smul_eq_mul]
      _ ≤ _ := by
        apply intervalIntegral.integral_mono_on (le_of_lt hmid)
          (continuous_const.intervalIntegrable _ _) (energy_integrable pWitness P11 _ _)
        intro x hx
        unfold energy
        exact pow_le_pow_left₀ (le_of_lt lowerSlope_pos)
          ((P11_deriv_lower x hx).trans (le_abs_self _)) _
  have hsub : (∫ x in x0..x1, energy pWitness P11 x) ≤
      ∫ x in leftI..rightI, energy pWitness P11 x := by
    apply intervalIntegral.integral_mono_interval hlo (le_of_lt hmid) hhi
      (Filter.Eventually.of_forall fun x => pow_nonneg (abs_nonneg _) _)
      (energy_integrable pWitness P11 _ _)
  calc
    _ ≤ (rightI-leftI)*upperSlope^pWitness := hupper
    _ ≤ 2*upperSlope^pWitness := mul_le_mul_of_nonneg_right hI (pow_nonneg (le_of_lt upperSlope_pos) _)
    _ < (1/100000000 : ℝ)*lowerSlope^pWitness := power_gap
    _ = (x1-x0)*lowerSlope^pWitness := by rw [hW]
    _ ≤ ∫ x in x0..x1, energy pWitness P11 x := hlower
    _ ≤ _ := hsub

def Phi (φ : ℝ→ℝ) : Prop :=
    StrictMonoOn φ (Ici 0) ∧ ConvexOn ℝ (Ici 0) φ

def Admissible (n : Nat) (P : Polynomial ℝ) : Prop :=
    P.natDegree≤n ∧ (∀ x∈Icc (-1:ℝ) 1, |P.eval x|≤1) ∧
      P≠T n ∧ P≠ -T n

def BojanovProblem2 : Prop :=
    ∀ n k : Nat, 1≤k → k≤n → ∀ P : Polynomial ℝ, Admissible n P →
      ∀ φ : ℝ→ℝ, Phi φ →
      (∫ x in eta n (k-1)..eta n k, φ (|P.derivative.eval x|)) <
      ∫ x in eta n (k-1)..eta n k, φ (|(T n).derivative.eval x|)

theorem degree11_original_reversal :
    Admissible 11 P11 ∧ Phi (fun t : ℝ => t^pWitness) ∧
      (∫ x in eta 11 2..eta 11 3, |(T 11).derivative.eval x|^pWitness) <
      ∫ x in eta 11 2..eta 11 3, |P11.derivative.eval x|^pWitness := by
  refine ⟨⟨P11_feasible_degree,P11_feasible_norm,P11_not_T,P11_not_negT⟩,
    ⟨witnessPhi_strict,witnessPhi_convex⟩,?_⟩
  rw [eta11_2,eta11_3]
  exact degree11_integral_reverse

theorem bojanov_problem2_false : ¬BojanovProblem2 := by
  intro H
  obtain ⟨ha,hφ,hrev⟩ := degree11_original_reversal
  have h := H 11 3 (by decide) (by decide) P11 ha (fun t=>t^pWitness) hφ
  exact (not_lt_of_ge (le_of_lt hrev)) h

#print axioms degree11_integral_reverse
#print axioms degree11_original_reversal
#print axioms bojanov_problem2_false
end BN
