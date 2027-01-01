import Criterion
import SourceSmooth
import Mixture
import Binomial

namespace FromHH
open MeasureTheory
open scoped ContDiff

/-- The sufficient pointwise derivative criterion, for the literal From
recursive bounds and all positive integer depths. No sign requirement at orders 0,1,2. -/
theorem answer_derivative : ∀ f : Jet, Smooth f → NonnegHigh f → Growth f → Nested f :=
  derivative_criterion

/-- The additional endpoint derivative test. -/
theorem answer_endpoint : ∀ f : Jet, Smooth f → NonnegHigh f →
    (∀ k≥1, f (2*(k+1)) 1≤(mid k-b (k+1))/r k*f (2*k+1) (b (k+1))) → Nested f :=
  direct_test

/-- Exact cutoff equation, every finite positive measure and quadratic addition,
and sharpness at the first upper comparison for every larger exponent. -/
theorem answer_cutoff : (∃! L, Cutoff L) ∧
    ∀ L, Cutoff L →
      (∀ ν : Measure ℝ, IsFiniteMeasure ν → Supported ν L → ∀ A B C : ℝ,
        Smooth (addJet (polyJet A B C) (mixJet ν)) ∧ Nested (addJet (polyJet A B C) (mixJet ν))) ∧
      (∀ l≥0, Nested (expJet l) ↔ l≤L) ∧
      (∀ l>L, U (expJet l) 1 < U (expJet l) 2) := by
  refine ⟨cutoff_unique,fun L h ↦ ⟨?_,fun l hl ↦ exp_range h hl,fun l hl ↦ exp_violates_first h hl⟩⟩
  intro ν hν hs A B C
  letI : IsFiniteMeasure ν := hν
  exact mixture_nested ν h hs A B C

/-- Actual smooth real function with arbitrary quadratic term plus integral,
with the source bounds evaluated on Mathlib's iterated derivatives. -/
theorem answer_actual_mixture (ν : Measure ℝ) [IsFiniteMeasure ν] {L : ℝ} (h : Cutoff L)
    (hs : Supported ν L) (A B C : ℝ) :
    let f : ℝ→ℝ := fun t ↦ A+B*t+C*t^2+∫ l, Real.exp (l*t) ∂ν
    ContDiffOn ℝ ∞ f I ∧ Nested (sourceJet f) := by
  have hN := mixture_nested ν h hs A B C
  have H := jet_to_source _ hN.1 hN.2
  have h0 : addJet (polyJet A B C) (mixJet ν) 0=(fun t : ℝ ↦ A+B*t+C*t^2+∫ l, Real.exp (l*t) ∂ν) := by
    ext t; simp [addJet,polyJet,mixJet,expJet]
  rw [h0] at H
  exact H

/-- The counterexample beyond the cutoff is an actual absolutely monotone
smooth exponential, including derivative orders zero, one and two. -/
theorem actual_exp_violation {L l : ℝ} (h : Cutoff L) (hl : L<l) :
    let f : ℝ→ℝ := fun t ↦ Real.exp (l*t)
    ContDiffOn ℝ ∞ f I ∧ (∀ j x, x∈I → 0≤sourceJet f j x) ∧
      U (sourceJet f) 1 < U (sourceJet f) 2 := by
  have hp : 0<l := h.1.trans hl
  have h0 : expJet l 0=(fun t : ℝ ↦ Real.exp (l*t)) := by ext t; simp [expJet]
  have he : ∀ j x, x∈I → sourceJet (expJet l 0) j x=expJet l j x :=
    fun j x hx ↦ jet_matches_iterated _ (expJet_smooth l) j hx
  rw [h0] at he
  refine ⟨?_,?_,?_⟩
  · simpa only [←h0] using jet_contDiffOn (expJet l) (expJet_smooth l)
  · intro j x hx; rw [he j x hx]; unfold expJet; positivity
  · rw [U_congr_on _ _ he,U_congr_on _ _ he]
    exact exp_violates_first h hl

#print axioms FromHH.answer_derivative
#print axioms FromHH.answer_endpoint
#print axioms FromHH.answer_cutoff
#print axioms FromHH.actual_derivative_criterion
#print axioms FromHH.actual_endpoint_criterion
#print axioms FromHH.answer_actual_mixture
#print axioms FromHH.actual_exp_violation
#print axioms FromHH.jet_matches_iterated
#print axioms FromHH.a_choose
#print axioms FromHH.d_source
#print axioms FromHH.poly_exact
#print axioms FromHH.integral_diff
#print axioms FromHH.tangent_average
#print axioms FromHH.gap_six
#print axioms FromHH.T_lower
#print axioms FromHH.later_steps
#print axioms FromHH.F_over_cube_strict
#print axioms FromHH.cutoff_unique
#print axioms FromHH.exp_upper_iff
#print axioms FromHH.mix_deriv
#print axioms FromHH.integrated_nested
end FromHH
