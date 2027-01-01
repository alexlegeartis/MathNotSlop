import Mixture
import Blocks
import Interpolation

open Filter Set Finset Real
open scoped Topology
namespace Density

noncomputable section

/-- Zero-based encoding of the characteristic function on positive integers. -/
def indicator (A : Set ℕ) (n : ℕ) : ℝ := by
  classical
  exact if n+1∈A then 1 else 0

theorem indicator_unit (A : Set ℕ) : UnitSeq (indicator A) := by
  classical
  intro n
  unfold indicator
  split <;> norm_num

/-- The source weighted density ratio, with k=i+1 in the finite sum. -/
def sourceOrdinary (A : Set ℕ) (α : ℝ) (n : ℕ) :=
  (∑ i∈range n,weight α i*indicator A i)/H α n

/-- The source analytic density series, with the factor t outside the sum. -/
def sourceAnalytic (A : Set ℕ) (α t : ℝ) :=
  t*(∑' i : ℕ, weight α i*exp (-t*H α (i+1))*indicator A i)

def sourceProfile (A : Set ℕ) (α : ℝ) (hα : -1≤α) :=
  interp (actualClock α hα) (indicator A)

theorem source_clock_zero (α : ℝ) (hα : -1≤α) : (actualClock α hα).H 0=0 := by
  simp [actualClock,H]

theorem source_ordinary_eq (A : Set ℕ) (α : ℝ) (hα : -1≤α) :
    sourceOrdinary A α = ordinary (actualClock α hα) (indicator A) := by
  funext n
  unfold sourceOrdinary ordinary cum
  simp only [step_actual]
  rfl

theorem source_analytic_eq (A : Set ℕ) (α : ℝ) (hα : -1≤α) :
    sourceAnalytic A α = Delta (actualClock α hα) (indicator A) := by
  funext t
  unfold sourceAnalytic Delta
  rw [← tsum_mul_left]
  congr 1
  funext n
  simp only [rateWeight,step_actual,survival]
  change t*(weight α n*exp (-t*H α (n+1))*indicator A n)=t*weight α n*exp (-t*H α (n+1))*indicator A n
  ring

/-- Giuliano--Grekos--Mišík (2010), Open Problem 1(b), for every set of
    positive integers and all real parameters -1<=alpha<=beta.
    The sole external input is the classical scaled gamma/tempered-stable
    probability transform, declared in Mixture.LaplacePrior. -/
theorem problem1b (prior : LaplacePrior) (A : Set ℕ) (α β : ℝ) (hα : -1≤α) (hαβ : α≤β) :
    liminf (sourceAnalytic A β) posZero≤liminf (sourceAnalytic A α) posZero ∧
    liminf (sourceAnalytic A α) posZero≤limsup (sourceAnalytic A α) posZero ∧
    limsup (sourceAnalytic A α) posZero≤limsup (sourceAnalytic A β) posZero := by
  rw [source_analytic_eq A α hα,source_analytic_eq A β (hα.trans hαβ)]
  exact analytic_nesting prior α β hα hαβ (indicator A) (indicator_unit A)

/-- Upper endpoint equality, with the original locally uniform
    sequential plateau criterion on the continuous weighted clock. -/
theorem upper_endpoint_criterion (A : Set ℕ) (α : ℝ) (hα : -1≤α) :
    limsup (sourceAnalytic A α) posZero=limsup (sourceOrdinary A α) atTop ↔
      UniformPlateau (actualClock α hα) (indicator A) (limsup (sourceOrdinary A α) atTop) := by
  rw [source_analytic_eq A α hα,source_ordinary_eq A α hα]
  let C := actualClock α hα
  have hf := (actual_near_and_fine α hα).2
  have h0 := source_clock_zero α hα
  have hp := upper_uniform_iff C h0 hf (indicator A) (indicator_unit A)
  rw [(interp_endpoints C h0 hf (indicator A) (indicator_unit A)).2] at hp
  exact hp

/-- Lower endpoint equality, likewise with the sequential plateau. -/
theorem lower_endpoint_criterion (A : Set ℕ) (α : ℝ) (hα : -1≤α) :
    liminf (sourceAnalytic A α) posZero=liminf (sourceOrdinary A α) atTop ↔
      UniformPlateau (actualClock α hα) (indicator A) (liminf (sourceOrdinary A α) atTop) := by
  rw [source_analytic_eq A α hα,source_ordinary_eq A α hα]
  let C := actualClock α hα
  have hf := (actual_near_and_fine α hα).2
  have h0 := source_clock_zero α hα
  have hp := lower_uniform_iff C h0 hf (indicator A) (indicator_unit A)
  rw [(interp_endpoints C h0 hf (indicator A) (indicator_unit A)).1] at hp
  exact hp

theorem ordinary_profile_endpoints (A : Set ℕ) (α : ℝ) (hα : -1≤α) :
    liminf (sourceProfile A α hα) atTop=liminf (sourceOrdinary A α) atTop ∧
    limsup (sourceProfile A α hα) atTop=limsup (sourceOrdinary A α) atTop := by
  rw [source_ordinary_eq A α hα]
  exact interp_endpoints _ (source_clock_zero α hα) (actual_near_and_fine α hα).2
    (indicator A) (indicator_unit A)

/-- Open Problem 1(a) and the stronger companion of all logarithmic
    lower/upper endpoint pairs, with actual subsets of the positive integers. -/
theorem problem1a (a b : ℝ) (ha : 0≤a) (hab : a≤b) (hb : b≤1) :
    ∃ A : Set ℕ, A⊆Ioi 0 ∧
      liminf (sourceOrdinary A (-1)) atTop=a ∧
      limsup (sourceOrdinary A (-1)) atTop=b ∧
      liminf (sourceAnalytic A (-1)) posZero=a ∧
      limsup (sourceAnalytic A (-1)) posZero=b := by
  classical
  obtain ⟨z,hbin,hlo,hhi,hal,haU⟩ := logarithmic_realize a b ha hab hb
  let A : Set ℕ := {k | 0<k ∧ z (k-1)=1}
  have hA : A⊆Ioi 0 := by intro k hk; exact hk.1
  have hInd : indicator A=z := by
    funext i
    unfold indicator
    have hh : i+1∈A ↔ z i=1 := by simp [A]
    rw [hh]
    rcases hbin i with h|h <;> simp [h]
  refine ⟨A,hA,?_⟩
  rw [source_ordinary_eq A (-1) le_rfl,source_analytic_eq A (-1) le_rfl,hInd]
  exact ⟨hlo,hhi,hal,haU⟩

end
end Density

#print axioms Density.problem1a
#print axioms Density.problem1b
#print axioms Density.upper_endpoint_criterion
#print axioms Density.lower_endpoint_criterion
#print axioms Density.ordinary_profile_endpoints
#print axioms Density.source_ordinary_eq
#print axioms Density.source_analytic_eq
#print axioms Density.LaplacePrior
#print axioms Density.actual_near_and_fine
#print axioms Density.mixture_prefix
#print axioms Density.abel_hasSum
#print axioms Density.plateau_necessary
#print axioms Density.realize_pair
#print axioms ClockRound.greedy
