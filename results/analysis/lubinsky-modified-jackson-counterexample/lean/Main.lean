import HardyDiagonal
import Rellich
open scoped ENNReal Topology Polynomial
open Filter Set MeasureTheory Polynomial
namespace Jackson
noncomputable section

/-- Literal counterexample to Lubinsky's 2005 manuscript Remark (d), p. 5:
the unbounded gap at every degree and positive tail radius. The sole premise
is classical polynomial completeness for the Gaussian itself. -/
theorem lubinsky_counterexample (hermite : HermiteInput) :
    ∃ W : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) W ∧
      (∀ x, 0<W x) ∧ (∀ x, W (-x)=W x) ∧
      (∀ x, W x≤G x) ∧ (∀ x, |x|≤1 → W x=G x) ∧
      (∀ P : ℝ[X], Integrable (fun x => (P.eval x*W x)^2)) ∧
      PolyDenseL2 W ∧
      ∀ (d : ℕ) (R : ℝ), 0<R → ∀ M : ℝ,
        ∃ f : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧
          0<nrm W (deriv f) ∧
          M<(approxError W f d-tailNorm W f R)/nrm W (deriv f) := by
  refine ⟨Wfinal,Wfinal_smooth,Wfinal_pos,Wfinal_even,Wfinal_bound,?_,?_,final_dense hermite,?_⟩
  · intro x hx
    apply Wfinal_center
    nlinarith [abs_mul_abs_self x,abs_nonneg x]
  · exact poly_sq_integrable Wfinal_smooth.continuous (fun x => (Wfinal_pos x).le) Wfinal_bound
  · intro d R hR M
    exact counterexample_ratio d hR M

def pApprox (p : ℝ≥0∞) (W f : ℝ → ℝ) (n : ℕ) : ℝ :=
  sInf {z : ℝ | ∃ P : ℝ[X], P.natDegree≤n ∧ z=pw p W (fun x => f x-P.eval x)}

theorem pApprox_le (p : ℝ≥0∞) (W f : ℝ → ℝ) (n : ℕ) (P : ℝ[X])
    (hP : P.natDegree≤n) :
    pApprox p W f n ≤ pw p W (fun x => f x-P.eval x) := by
  apply csInf_le
  · refine ⟨0,?_⟩
    rintro z ⟨Q,hQ,rfl⟩
    exact pn_nonneg ..
  · exact ⟨P,hP,rfl⟩

/-- The companion sufficient condition, all real exponents 1≤p≤infinity.
The only external theorem used here is the unweighted compact interval
Sobolev embedding. The positive weight, anchored Hardy estimate and density
on compactly supported continuous functions are precisely problem hypotheses. -/
theorem hardy_sufficient (rellich : IntervalRellichInput)
    {p : ℝ≥0∞} (hp : 1≤p) {W : ℝ → ℝ} (hWc : Continuous W)
    (hWp : ∀ x, 0<W x) (hWm : MemLp W p volume)
    {C : ℝ} (hC : 0≤C) (hH : Hardy p W C) (hD : CompactDensity p W) :
    ∃ η ξ : ℕ → ℝ,
      (∀ n, 0<η n ∧ 0<ξ n) ∧ StrictMono ξ ∧
      Tendsto η atTop (𝓝 0) ∧ Tendsto ξ atTop atTop ∧
      ∀ n f, LocAC f → MemLp (wn W (deriv f)) p volume →
        ∃ P : Polynomial ℝ, P.natDegree≤n ∧
        MemLp (wn W (fun x => f x-P.eval x)) p volume ∧
        pw p W (fun x => f x-P.eval x) ≤ η n*pw p W (deriv f)+ptail p W f (ξ n) ∧
        pApprox p W f n ≤ η n*pw p W (deriv f)+ptail p W f (ξ n) := by
  obtain ⟨η,ξ,hpos,hmono,hη,hξ,h⟩ :=
    modified_jackson (compact_cutoff_of_rellich rellich) hp hWc hWp hWm hC hH hD
  refine ⟨η,ξ,hpos,hmono,hη,hξ,?_⟩
  intro n f hfa hfm
  obtain ⟨P,hP,hm,he⟩ := h n f hfa hfm
  exact ⟨P,hP,hm,he,(pApprox_le p W f n P hP).trans he⟩

end
end Jackson

#print axioms Jackson.lubinsky_counterexample
#print axioms Jackson.counterexample_ratio
#print axioms Jackson.density_transfer
#print axioms Jackson.hardy_sufficient
#print axioms Jackson.compact_cutoff_of_rellich
#print axioms Jackson.modified_jackson
#print axioms Jackson.generalized_approx
#print axioms Jackson.pApprox_le
