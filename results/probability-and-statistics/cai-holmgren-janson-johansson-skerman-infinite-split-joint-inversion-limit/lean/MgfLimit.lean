import MgfInduct
import Linear

noncomputable section
open Filter Finset Set Real MeasureTheory
open scoped BigOperators Topology ENNReal InnerProductSpace
namespace SplitLimit

-- Classical uniform-integrability convergence: a uniformly bounded second
-- moment implies uniform integrability; the continuous mapping theorem and
-- weak convergence then imply convergence of expectations (Billingsley).
-- All hypotheses are ordinary real continuous test functions, independent
-- of the tree and its moment-generating functions.
def WeakExpectationPrior : Prop :=
  ∀ {d:ℕ} (P:ℕ→Law d) (Z:Law d),
    (∀ g:E d→ℝ,Continuous g→(∃ C:ℝ,∀ x,|g x|≤C)→
        Tendsto (fun n=>∫ x,g x ∂(P n).μ) atTop (𝓝 (∫ x,g x ∂Z.μ)))→
    ∀ f:E d→ℝ,Continuous f→
    (∃ C:ℝ,∀ n,Integrable (fun x=>(f x)^2) (P n).μ ∧ (∫ x,(f x)^2 ∂(P n).μ)≤C)→
    Integrable f Z.μ ∧ Tendsto (fun n=>∫ x,f x ∂(P n).μ) atTop (𝓝 (∫ x,f x ∂Z.μ))

theorem mgf_converges (wf:WassersteinFacts) (we:WeakExpectationPrior) {d:ℕ} {P:ℕ→Law d} {Z:Law d}
    (hconv:Tendsto (fun n=>w2 (P n) Z) atTop (𝓝 0)) {K ε:ℝ}
    (hb:∀ n (t:E d),‖t‖≤ε→mgfOK (P n) t ∧ mgf (P n) t≤Real.exp (K*‖t‖^2))
    (t:E d) (ht:‖t‖≤ε/2):mgfOK Z t ∧ Tendsto (fun n=>mgf (P n) t) atTop (𝓝 (mgf Z t)):=by
  have ht2:‖(2:ℝ) • t‖≤ε:=by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]; linarith
  have H (x:E d): (Real.exp ⟪t,x⟫_ℝ)^2=Real.exp ⟪(2:ℝ) • t,x⟫_ℝ:=by rw [←Real.exp_nat_mul,real_inner_smul_left]; norm_num
  apply we P Z (wf.weak d P Z hconv) (fun x=>Real.exp ⟪t,x⟫_ℝ) (by fun_prop)
  refine ⟨Real.exp (K*‖(2:ℝ) • t‖^2),fun n=>?_⟩
  simp_rw [H]; exact hb n _ ht2

lemma linear_mgf (lf:L2Facts) {d e:ℕ} (C:E d→L[ℝ] E e) (P:Law d) (t:E e)
    (hi:mgfOK P (ContinuousLinearMap.adjoint C t)):
    mgfOK (linearLaw lf C P) t ∧ mgf (linearLaw lf C P) t=mgf P (ContinuousLinearMap.adjoint C t):=by
  have H (x:E d):Real.exp ⟪t,C x⟫_ℝ=Real.exp ⟪ContinuousLinearMap.adjoint C t,x⟫_ℝ:=by rw [ContinuousLinearMap.adjoint_inner_left]
  have hI:Integrable (fun x=>Real.exp ⟪t,C x⟫_ℝ) P.μ:=by simp_rw [H]; exact hi
  have hmeas:Measurable (fun x:E e=>Real.exp ⟪t,x⟫_ℝ):=by fun_prop
  have ho:mgfOK (linearLaw lf C P) t:=by
    unfold mgfOK; rw [linearLaw_eq]
    exact (integrable_map_measure hmeas.aestronglyMeasurable C.continuous.measurable.aemeasurable).mpr hI
  refine ⟨ho,?_⟩
  unfold mgf; rw [linearLaw_eq,integral_map C.continuous.measurable.aemeasurable hmeas.aestronglyMeasurable]; simp_rw [H]

end SplitLimit
