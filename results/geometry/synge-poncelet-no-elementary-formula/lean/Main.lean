import Differential
import FullGeometry
import IntervalRel
open Filter Topology Polynomial
open scoped BigOperators
namespace Synge
noncomputable section
/-- The parameter change A=2(z+π/6). The original angle germ is centered at π/3. -/
def angleComplex (A : ℂ) : ℂ := Xgerm (A/2-theta)
lemma angleComplex_pullback : (fun z : ℂ => angleComplex (2*(z+theta)))=Xgerm := by
  funext z
  unfold angleComplex
  congr 1 <;> ring
lemma angleComplex_real (A : ℝ) : angleComplex (A:ℂ)=(angleLim A:ℂ) := by
  rw [angleLim,lim_cast]
  unfold angleComplex angleParam theta
  push_cast <;> rfl
lemma angleComplex_analytic {A : ℝ} (hA : 0<A) (hA' : A<Real.pi) :
    AnalyticAt ℂ angleComplex (A:ℂ) := by
  have h : (fun z : ℂ => z/2-theta) (A:ℂ)=(angleParam A:ℂ) := by
    unfold angleParam theta
    push_cast <;> rfl
  have hc : AnalyticAt ℂ (fun z : ℂ => z/2-theta) (A:ℂ) := by fun_prop
  change AnalyticAt ℂ (fun z : ℂ => Xgerm (z/2-theta)) (A:ℂ)
  simpa only [Function.comp_def] using (X_analytic_real (good_angle hA hA')).comp_of_eq hc h
/-- The differential-algebra obstruction in the affine coordinate z=A/2−π/6.
    Classical affine change of variable preserves differential algebraicity. -/
theorem noDA_angle (DHR : DHRInput) (changeD : ChangeDerivationInput) (arith : DAArithmeticInput) :
    ¬ DAlg deriv RA (fun z => angleComplex (2*(z+theta))) := by
  rw [angleComplex_pullback]
  exact noDA_Xgerm DHR changeD arith
/-- No differentially-algebraic formula germ can agree with the limit germ.
    In particular, elementary formula germs are excluded by classical DA closure. -/
theorem noDA_agreement (DHR : DHRInput) (changeD : ChangeDerivationInput)
    (arith : DAArithmeticInput) (f : ℂ → ℂ) (hf : DAlg deriv RA f)
    (he : f =ᶠ[𝓝 (0:ℂ)] Xgerm) : False := by
  apply noDA_Xgerm DHR changeD arith
  obtain ⟨r,s,a,ha,han,hrel⟩ := hf
  have hd : ∀ᶠ z in 𝓝 (0:ℂ), ∀ i : Fin (r+1), (deriv^[i.val]) f z = (deriv^[i.val]) Xgerm z := by
    apply eventually_all.2
    intro i
    filter_upwards [he.iteratedDeriv i.val] with z hz
    simpa only [iteratedDeriv_eq_iterate] using hz
  refine ⟨r,s,a,ha,han,?_⟩
  filter_upwards [hrel,hd.filter_mono nhdsWithin_le_nhds] with z hz hdz
  simpa only [hdz] using hz
/-- For every admissible original isosceles triangle, the exact contact iteration
    converges to the real trace of Xgerm; this germ is differentially transcendental. -/
theorem synge_poncelet (DHR : DHRInput) (changeD : ChangeDerivationInput) (arith : DAArithmeticInput) :
    (∀ A : ℝ, 0<A → A<Real.pi →
      (∀ i : Fin 3, vertex (angleParam A) 0 i =
        if i=0 then (1,0) else if i=1 then (-Real.cos A,Real.sin A)
        else (-Real.cos A,-Real.sin A)) ∧
      (∀ n i, touch (angleParam A) n i=vertex (angleParam A) (n+1) i) ∧
      (∀ i, Tendsto (fun n => vertex (angleParam A) n i) atTop (𝓝 (angleLim A,0))) ∧
      (angleLim A : ℂ)=Xgerm (angleParam A : ℂ) ∧
      AnalyticAt ℂ Xgerm (angleParam A : ℂ)) ∧
    ¬ DAlg deriv RA (fun z => angleComplex (2*(z+theta))) := by
  exact ⟨fun _ hA hA' => original_family hA hA',noDA_angle DHR changeD arith⟩
end
end Synge
#print axioms Synge.incircle_unique
#print axioms Synge.contact_unique
#print axioms Synge.step_contact
#print axioms Synge.vertex_tendsto
#print axioms Synge.original_family
#print axioms Synge.B_local
#print axioms Synge.DL_pole
#print axioms Synge.no_coboundary
#print axioms Synge.noDA_Xgerm
#print axioms Synge.noDA_agreement
#print axioms Synge.angleComplex_real
#print axioms Synge.angleComplex_analytic
#print axioms Synge.synge_poncelet
#print axioms Synge.disk_inside
#print axioms Synge.contact_on_sides
#print axioms Synge.lim_cast
#print axioms Synge.noDA_V
#print axioms Synge.no_poly_relation_interval
