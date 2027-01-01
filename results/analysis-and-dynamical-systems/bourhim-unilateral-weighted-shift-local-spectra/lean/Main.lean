import Fat
import Counter
import RadiusLimit

open Set Filter
open scoped ENNReal NNReal Topology
namespace Bourhim
noncomputable section

/-- The actual bounded operator acts on the unit coordinate vectors
as the original positive unilateral weighted shift. -/
theorem shift_basis (W : Weights) (k : ℕ) :
    W.S (e k)=(W.w k:ℂ) • e (k+1) := by
  apply lp.ext
  funext n
  cases n with
  | zero =>
    rw [W.S_zero,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,e_ne (by omega),mul_zero]
  | succ n =>
    rw [W.S_succ,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
    by_cases h : n=k
    · subst n
      simp only [e_self,mul_one]
    · rw [e_ne h,e_ne (by omega),mul_zero,mul_zero]

/-- Bourhim, Studia Math. 163 (2004), §3.2, p.51; arXiv:math/0303070 p.12.
The root-limsup formulation is equal to the ordinary spectral radius by the
classical spectral radius formula and the disk formula in SpectrumInput.
The only previously open implication r=r3 -> fat is proved in Fat.lean. -/
theorem main_equivalence (three : ThreeInput) (co : CoeffInput)
    (sp : SpectrumInput) (loc : LocalInput) (dc : DunfordInput) (W : Weights) :
    (W.Fat ↔ W.CondC) ∧
    (W.CondC ↔ limsup (root (fun n=>‖W.S^n‖)) atTop=limsup (root W.beta) atTop) := by
  rw [← W.r_limsup,← W.r3_limsup]
  exact W.equivalence three co sp loc dc

/-- One actual unilateral shift and one vector refute both original questions
(Bourhim 2004, p.50; 2003 preprint p.11), with the exact two growth rates
and the asserted local-resolvent point. No special shift existence is assumed. -/
theorem main_counterexample (ta : TaylorInput) (co : CoeffInput) (normal : NormalInput) :
    ∃ (W : Weights) (x : H), x≠0 ∧
      limsup (root W.beta) atTop=1 ∧
      limsup (root (fun n=>‖W.S^n‖)) atTop=Real.exp 8 ∧
      1≤limsup (root (fun n=>‖(W.S^n : H →L[ℂ] H) x‖)) atTop ∧
      (1/2:ℂ)∈W.LocalRes x ∧
      W.LocalSpec x≠Metric.closedBall 0 (limsup (root (fun n=>‖(W.S^n : H →L[ℂ] H) x‖)) atTop) ∧
      ¬Metric.closedBall 0 (limsup (root W.beta) atTop)⊆W.LocalSpec x := by
  obtain ⟨W,x,hx,h3,hr,hx',hres,hQ1,hQ2⟩ := counterexample ta co normal
  refine ⟨W,x,hx,?_,?_,?_,hres,?_,?_⟩
  · rw [← W.r3_limsup]; exact h3
  · rw [← W.r_limsup]; exact hr
  · rw [← W.rx_limsup]; exact hx'
  · rw [← W.rx_limsup]; exact hQ1
  · rw [← W.r3_limsup]; exact hQ2

/-- The same equivalence stated with the actual ordinary spectral radius. -/
theorem main_equivalence_radius (three : ThreeInput) (co : CoeffInput)
    (sp : SpectrumInput) (loc : LocalInput) (dc : DunfordInput) (W : Weights) :
    (W.Fat ↔ W.CondC) ∧
    (W.CondC ↔ (spectralRadius ℂ W.S).toReal=limsup (root W.beta) atTop) := by
  rw [W.r_spectralRadius_toReal sp,← W.r3_limsup]
  exact W.equivalence three co sp loc dc

/-- The actual mathlib spectral radius has the asserted value in the
counterexample, using the established ordinary disk characterization. -/
theorem main_counterexample_radius (ta : TaylorInput) (co : CoeffInput)
    (normal : NormalInput) (sp : SpectrumInput) :
    ∃ (W : Weights) (x : H), x≠0 ∧ W.r3=1 ∧
      (spectralRadius ℂ W.S).toReal=Real.exp 8 ∧
      1≤W.rx x ∧ (1/2:ℂ)∈W.LocalRes x ∧
      W.LocalSpec x≠Metric.closedBall 0 (W.rx x) ∧
      ¬Metric.closedBall 0 W.r3⊆W.LocalSpec x := by
  obtain ⟨W,x,hx,h3,hr,hx',hres,hQ1,hQ2⟩ := counterexample ta co normal
  exact ⟨W,x,hx,h3,(W.r_spectralRadius_toReal sp).trans hr,hx',hres,hQ1,hQ2⟩

#print axioms Weights.r_limit
#print axioms Weights.r_spectralRadius_toReal
#print axioms main_equivalence_radius
#print axioms main_counterexample_radius
#print axioms shift_basis
#print axioms rate_limsup
#print axioms Weights.minus_inj
#print axioms Weights.no_local_inside
#print axioms makeCorrection
#print axioms Iteration.exact_powers
#print axioms main_equivalence
#print axioms main_counterexample

end
end Bourhim
