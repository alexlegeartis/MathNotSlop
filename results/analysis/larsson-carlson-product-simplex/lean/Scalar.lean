import Norm
open scoped NNReal ENNReal
open MeasureTheory Set Filter Topology
namespace Carlson
noncomputable section
variable {α:Type} [MeasurableSpace α]

/-- Literal statement for a real-normed codomain, with no restriction
to nonnegative functions. In particular this covers real and complex functions. -/
def VectorLiteral (E:Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    (p:Params) (μ:Measure α) (w:Weights α) (A:ℝ≥0) : Prop :=
  ∀ f:α→E, Measurable f →
    eLpNorm (fun x=>(w.w0 x:ℝ) • f x) (exponent p.d0) μ<∞ →
    eLpNorm (fun x=>(w.w1 x:ℝ) • f x) (exponent p.d1) μ<∞ →
    eLpNorm (fun x=>(w.w x:ℝ) • f x) (exponent p.d) μ ≤
      (A:ℝ≥0∞)*(eLpNorm (fun x=>(w.w0 x:ℝ) • f x) (exponent p.d0) μ)^p.θ*
      (eLpNorm (fun x=>(w.w1 x:ℝ) • f x) (exponent p.d1) μ)^(1-p.θ)

lemma norm_reduction {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d:ℝ) (μ:Measure α) (w:α→ℝ≥0) (f:α→E) :
    L d μ (mulF w (fun x=>‖f x‖₊))=
      eLpNorm (fun x=>(w x:ℝ) • f x) (exponent d) μ := by
  unfold L
  apply eLpNorm_congr_enorm_ae
  filter_upwards with x
  simp [mulF,enorm,nnnorm_smul]

theorem vector_of_test {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {p:Params} {μ:Measure α} {w:Weights α} {A:ℝ≥0}
    (h:TestBound p μ w A) : VectorLiteral E p μ w A := by
  intro f hf b0 b1
  have H := test_to_literal h (fun x=>‖f x‖₊) hf.nnnorm
    (by rwa [norm_reduction]) (by rwa [norm_reduction])
  simpa only [norm_reduction] using H

theorem scalar_iff_test (p:Params) (μ:Measure α) (w:Weights α) (A:ℝ≥0) :
    VectorLiteral ℝ p μ w A ↔ TestBound p μ w A := by
  refine ⟨?_,vector_of_test⟩
  intro h; apply literal_to_test; intro f hf b0 b1
  let g : α→ℝ := fun x=>f x
  have e : (fun x=>‖g x‖₊)=f := by
    funext x; exact Real.nnnorm_of_nonneg (f x).2
  have e0 := norm_reduction p.d0 μ w.w0 g
  have e1 := norm_reduction p.d1 μ w.w1 g
  have eT := norm_reduction p.d μ w.w g
  rw [e] at e0 e1 eT
  rw [e0,e1,eT]
  exact h g hf.coe_nnreal_real (by rwa [←e0]) (by rwa [←e1])

end
end Carlson
