import BMO
import Operator

noncomputable section
open Set MeasureTheory Filter Topology
namespace AV

/-- Established external theorem: Aleman–Peláez (2012), Theorem C, as
    restated explicitly in Limani–Malman, Theorem 1.1, p.3, using the
    reverse Jensen formulation (2) on p.2–3. The Hardy integrability
    hypothesis is included, although the restatement does not need it
    separately. CenterBMO uses the equivalent local-constant formulation. -/
def APcriterion : Prop :=
  ∀ (p : ℝ), 0<p → ∀ (g : ℂ→ℂ) (b : ℝ→ℂ), BMOA g b →
    ∀ lam : ℂ, lam≠0 → Hardy p (fun z=>Complex.exp (g z/lam)) →
      (Resolvent p g lam ↔ RJ (logweight p lam b))

/-- Established external theorem: Aleman–Siskakis (1995), pp. 149–158,
    as quoted in the introduction of Limani–Malman (p.1). -/
def ASbounded : Prop :=
  ∀ (p : ℝ), 0<p → ∀ (g : ℂ→ℂ) (b : ℝ→ℂ), BMOA g b → BoundedVolterra p g

theorem symbol_bounded (asb : ASbounded) {p : ℝ} (hp : 0<p) :
    BoundedVolterra p symbol := asb p hp symbol boundary symbol_BMOA

theorem symbol_exp_Hardy {p : ℝ} (hp : 0<p) (lam : ℂ) :
    Hardy p (fun z=>Complex.exp (symbol z/lam)) := by
  convert exp_Hardy hp (1/lam) using 1
  funext z; congr 1; rw [div_eq_mul_inv,one_div,mul_comm]

/-- Every exponential is Hardy for every positive finite p, while the
    actual Volterra spectrum is the indicated closed disk. Only the
    established Aleman–Peláez criterion is a typed external premise. -/
theorem sharp_spectrum (ap : APcriterion) {p : ℝ} (hp : 0<p) :
    spec p symbol = Metric.closedBall ((p:ℂ)/2) (p/2) := by
  apply spectrum268 hp _ (zero_spectral p symbol)
  intro z hz
  change ¬¬Resolvent p symbol z ↔ _
  rw [not_not,ap p hp symbol boundary symbol_BMOA z hz (symbol_exp_Hardy hp z)]
  exact RJ_logweight p z

theorem rhs_of_proposed_formula :
    ({0} : Set ℂ) ∪ {lam : ℂ | lam≠0 ∧ ¬Hardy 2 (fun z=>Complex.exp (symbol z/lam))} = {0} := by
  ext lam
  simp [symbol_exp_Hardy (p:=2) (by norm_num) lam]

theorem counterexample (ap : APcriterion) :
    ∃ g : ℂ→ℂ, ∃ b : ℝ→ℂ, BMOA g b ∧
      (∀ p : ℝ, 0<p → ∀ c : ℂ, Hardy p (fun z=>Complex.exp (c*g z))) ∧
      (∀ p : ℝ, 0<p → spec p g = Metric.closedBall ((p:ℂ)/2) (p/2)) ∧
      spec 2 g ≠ ({0} : Set ℂ) ∪ {lam : ℂ | lam≠0 ∧ ¬Hardy 2 (fun z=>Complex.exp (g z/lam))} := by
  refine ⟨symbol,boundary,symbol_BMOA,fun p hp c=>exp_Hardy hp c,fun p hp=>sharp_spectrum ap hp,?_⟩
  rw [rhs_of_proposed_formula,sharp_spectrum ap (by norm_num : (0:ℝ)<2)]
  intro h
  have hh : (1:ℂ)∈Metric.closedBall (((2:ℝ):ℂ)/2) (2/2) := by norm_num [Metric.mem_closedBall,dist_eq_norm]
  rw [h] at hh
  simp at hh

theorem complete_counterexample (asb : ASbounded) (ap : APcriterion) :
    ∃ g : ℂ→ℂ, ∃ b : ℝ→ℂ, BMOA g b ∧
      (∀ p : ℝ, 0<p → BoundedVolterra p g) ∧
      (∀ p : ℝ, 0<p → ∀ c : ℂ, Hardy p (fun z=>Complex.exp (c*g z))) ∧
      (∀ p : ℝ, 0<p → spec p g = Metric.closedBall ((p:ℂ)/2) (p/2)) ∧
      spec 2 g ≠ ({0} : Set ℂ) ∪ {lam : ℂ | lam≠0 ∧ ¬Hardy 2 (fun z=>Complex.exp (g z/lam))} := by
  refine ⟨symbol,boundary,symbol_BMOA,fun p hp=>symbol_bounded asb hp,
    fun p hp c=>exp_Hardy hp c,fun p hp=>sharp_spectrum ap hp,?_⟩
  rw [rhs_of_proposed_formula,sharp_spectrum ap (by norm_num : (0:ℝ)<2)]
  intro h
  have hh : (1:ℂ)∈Metric.closedBall (((2:ℝ):ℂ)/2) (2/2) := by norm_num [Metric.mem_closedBall,dist_eq_norm]
  rw [h] at hh
  simp at hh

#print axioms n_pos
#print axioms disjoint_E
#print axioms summable_exp_height
#print axioms radial268
#print axioms symbol_diff
#print axioms radial_limit
#print axioms exp_Hardy
#print axioms symbol_Hardy2
#print axioms compare_boundary
#print axioms power_bound
#print axioms sparse_total
#print axioms centered_exp
#print axioms RJ_model
#print axioms RJ_logweight
#print axioms symbol_BMOA
#print axioms zero_spectral
#print axioms sharp_spectrum
#print axioms counterexample
#print axioms complete_counterexample
end AV
