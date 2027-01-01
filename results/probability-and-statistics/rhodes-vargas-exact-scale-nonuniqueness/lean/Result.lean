import ProductScaling
import Evaluation
open MeasureTheory Set
open scoped ENNReal NNReal
set_option maxHeartbeats 1000000
namespace RV
noncomputable section

/-- Precisely the common one-dimensional logmultiplier convolution family,
including the source normalization and nondegeneracy at epsilon=1
for d=2. -/
structure MultiplierOK (v:ℝ) : Prop where
  atZero : nu v 0=Measure.dirac 0
  prob : ∀ t:ℝ,0≤t→IsProbabilityMeasure (nu v t)
  convolution : ∀ t u:ℝ,0≤t→0≤u→
    ((nu v t).prod (nu v u)).map (fun p:ℝ×ℝ=>p.1+p.2)=nu v (t+u)
  normalized : ∀ t:ℝ,0≤t→(∫⁻ x, ENNReal.ofReal (Real.exp x) ∂nu v t)=1
  nondegenerate : psi v 2<2

theorem multiplier_ok (N:NormalFacts) {v:ℝ} (hv:0≤v) (hv1:v<1) : MultiplierOK v :=
  ⟨nu_zero v,fun _ ht=>nu_prob N hv ht,fun _ _ ht hu=>nu_add_time N hv ht hu,
    fun _ ht=>nu_normalized N hv ht,nondegenerate N hv hv1⟩

/-- Actual distributions of planar random Radon measures. Standard
evaluation measurable space; identity on a probability law realizes the
random measure. Homogeneity and isotropy are invariances in law, not
ergodicity or a pointwise invariance claim. -/
structure Solution (v:ℝ) (P:Measure R2) : Prop where
  prob : IsProbabilityMeasure P
  meanLebesgue : bary P (fun m:R2=>(m:Measure Plane))=volume
  nonzero_on_ball : ∀ᵐ (m:R2) ∂P, 0<(m:Measure Plane) B
  homogeneous : ∀ a:Plane, P.map (RM.push (shift2 a))=P
  isotropic : ∀ q:O,P.map (rotRM q)=P
  exact_scaling : ∀ l:ℝ, (hl:0<l) → l<1 →
    P.map (zoom2 l hl.ne')=((nu v (logt l)).prod P).map (twoScaled l)

/-- RM is genuinely Radon on the Euclidean plane. -/
theorem planar_radon (m:R2) : Measure.Regular (m:Measure Plane) := inferInstance

theorem mixed_solution (N:NormalFacts) (H:HaarLaw) {v w:ℝ} (hv:0≤v) (hw:0≤w)
    (P:OneLaw v) (Q:OneLaw w) : Solution (v+w) (mixed H P Q) where
  prob := inferInstance
  meanLebesgue := mixed_mean H P Q
  nonzero_on_ball := mixed_nonzero H P Q
  homogeneous := mixed_station H P Q
  isotropic := mixed_iso H P Q
  exact_scaling := mixed_scaling N H hv hw P Q

/-- The joint law of (M(l A)) indexed by *all* Borel A inside the ball,
compared to the law of (l² exp Ω M(A)) with independent Ω.
zoom_eval and twoScaled_eval verify the exact evaluation expressions. -/
theorem source_joint_scaling {v:ℝ} {P:Measure R2} (h:Solution v P)
    (l:ℝ) (hl:0<l) (hl1:l<1) :
    P.map (evalBall ∘ zoom2 l hl.ne') =
      ((nu v (logt l)).prod P).map (evalBall ∘ twoScaled l) := by
  have E := congrArg (fun m:Measure R2=>m.map evalBall) (h.exact_scaling l hl hl1)
  rwa [Measure.map_map evalBall_meas (zoom2_meas _ _), Measure.map_map evalBall_meas (twoScaled_meas _)] at E

/-- Literal nontrivial scalar-factor unicity formulation (the right factor
is nonzero with positive probability, the left may even be zero).
Factors are finite nonnegative reals and the product laws are their
independence from the random measures. -/
def NonEquivalent (P Q:Measure R2) : Prop :=
  ∀ (D E:Measure ℝ≥0) [IsProbabilityMeasure D] [IsProbabilityMeasure E],
    E {c:ℝ≥0|c≠0}≠0 →
    (D.prod P).map (evalBall ∘ scaledObs) ≠ (E.prod Q).map (evalBall ∘ scaledObs)

/-- Whole original theorem of Note 2568: for every 0<γ<1 there are two
nontrivial homogeneous and isotropic random Radon measure laws on ℝ²,
mean planar Lebesgue measure, cutoff T=1/4 and the same exact Gaussian
logmultiplier N(-γ²t/2,γ²t), not equivalent even after independent
nonnegative finite random factors. All classical nonformalized inputs
are explicit (one-dimensional chaos, Gaussian formulas, Haar probability,
Radon standard Borel theorem, and standard equal-law coupling). -/
theorem rhodes_vargas (N:NormalFacts) (G:GMCInput) (HE:Nonempty HaarLaw)
    (S:RadonStandard) (C:CouplingTheorem) (γ:ℝ) (hγ:0<γ) (hγ1:γ<1) :
    MultiplierOK (γ^2) ∧ ∃ P Q:Measure R2,
      Solution (γ^2) P ∧ Solution (γ^2) Q ∧ NonEquivalent P Q := by
  have hv : 0<γ^2 := pow_pos hγ _
  have hv1 : γ^2<1 := by nlinarith [mul_pos (sub_pos.mpr hγ1) (show 0<γ+1 by linarith)]
  let v:=γ^2
  obtain ⟨H⟩:=HE
  obtain ⟨L,hL⟩:=G v hv hv1
  obtain ⟨K,hK⟩:=G (v/2) (by linarith) (by linarith)
  let _ : StandardBorelSpace R1 := S.line
  let _ : StandardBorelSpace R2 := S.plane
  have hv2: v/2+v/2=v := by ring
  refine ⟨multiplier_ok N hv.le hv1,mixed H L lebLaw,mixed H K K,?_,?_,?_⟩
  · have H1:=mixed_solution N H (show 0≤v from hv.le) (show (0:ℝ)≤0 from le_rfl) L lebLaw
    simpa [v] using H1
  · have H2:=mixed_solution N H (show 0≤v/2 by linarith) (show 0≤v/2 by linarith) K K
    rw [hv2] at H2
    exact H2
  · intro D E _ _ hE e
    have Hsep:=mixed_separate S C H L K K hK hK D E hE
    exact Hsep (scalar_family_implies e)

end
end RV
