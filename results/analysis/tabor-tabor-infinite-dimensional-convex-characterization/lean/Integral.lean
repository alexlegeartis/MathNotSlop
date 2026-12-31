import Cone
import MeasureUnique
import Mathlib.Analysis.Normed.Operator.NormedSpace
open Set Function MeasureTheory Filter
open scoped Topology
namespace Tabor
noncomputable section

variable {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]

theorem continuous_integrable (μ : Measure Z) [IsFiniteMeasure μ] (f : C(Z,ℝ)) :
  Integrable f μ := Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
    (ae_of_all _ (ContinuousMap.norm_coe_le_norm f))

def integralLM (μ : Measure Z) [IsFiniteMeasure μ] : C(Z,ℝ)→ₗ[ℝ]ℝ :=
  { toFun := fun f=>∫ x,f x ∂μ
    map_add' := by
      intro f g
      change (∫ x,f x+g x ∂μ)=(∫ x,f x ∂μ)+(∫ x,g x ∂μ)
      exact integral_add (continuous_integrable μ f) (continuous_integrable μ g)
    map_smul' := by
      intro r f
      change (∫ x,r•f x ∂μ)=r•∫ x,f x ∂μ
      exact integral_smul r f }

def integralCLM (μ : Measure Z) [IsFiniteMeasure μ] : C(Z,ℝ)→L[ℝ]ℝ :=
  (integralLM μ).mkContinuous (μ.real univ) (by
    intro f
    change ‖∫ x,f x ∂μ‖≤μ.real univ*‖f‖
    rw [mul_comm]
    exact norm_integral_le_of_norm_le_const (ae_of_all _ (ContinuousMap.norm_coe_le_norm f)))

theorem integralCLM_apply (μ : Measure Z) [IsFiniteMeasure μ] (f : C(Z,ℝ)) :
    integralCLM μ f=∫ x,f x ∂μ := rfl

def inequalityCone (ν μ : Measure Z) [IsFiniteMeasure ν] [IsFiniteMeasure μ] : Set C(Z,ℝ) :=
  {f | (∫ x,f x ∂ν)≤(∫ x,f x ∂μ)}

theorem inequalityCone_closed (ν μ : Measure Z) [IsFiniteMeasure ν] [IsFiniteMeasure μ] :
  ClosedCone (inequalityCone ν μ) := by
  refine ⟨?_,?_,?_,?_⟩
  · exact isClosed_le (integralCLM ν).continuous (integralCLM μ).continuous
  · simp [inequalityCone]
  · intro f g hf hg
    change integralCLM ν f ≤ integralCLM μ f at hf
    change integralCLM ν g ≤ integralCLM μ g at hg
    change integralCLM ν (f+g) ≤ integralCLM μ (f+g)
    simp only [map_add]
    exact add_le_add hf hg
  · intro r f hr hf
    change integralCLM ν f ≤ integralCLM μ f at hf
    change integralCLM ν (r•f) ≤ integralCLM μ (r•f)
    simp only [map_smul,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left hf hr

/-- The nontriviality of the two measures forces a proper inequality cone. -/
theorem inequalityCone_ne_univ (ν μ : Measure Z) [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (hdiff : ν≠μ) : inequalityCone ν μ≠univ := by
  intro he
  apply hdiff
  apply measure_unique_continuous ν μ
  intro f
  have h1 : f∈inequalityCone ν μ:=by rw [he]; trivial
  have h2 : -f∈inequalityCone ν μ:=by rw [he]; trivial
  change integralCLM ν f ≤ integralCLM μ f at h1
  change integralCLM ν (-f) ≤ integralCLM μ (-f) at h2
  simp only [map_neg] at h2
  exact le_antisymm h1 (neg_le_neg_iff.mp h2)

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {K : Set X} {W : Set E}
variable [MeasurableSpace K] [BorelSpace K]

/-- Scalar linear projections determine finite positive Borel measures on
an arbitrary compact subset of a real normed space. -/
theorem scalar_projection_separates (hK : IsCompact K) (ν μ : Measure K)
    [IsFiniteMeasure ν] [IsFiniteMeasure μ] (hdiff : ν≠μ) :
    ∃ l : X→L[ℝ]ℝ, Measure.map (fun x:K=>l x.val) ν ≠
      Measure.map (fun x:K=>l x.val) μ := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  by_contra! hsame
  have he (l : X→L[ℝ]ℝ) : integralCLM ν (expFunctional K l)=integralCLM μ (expFunctional K l) := by
    have hl : Measurable (fun x:K=>l x.val):=(l.continuous.comp continuous_subtype_val).measurable
    have Hν := integral_map (μ:=ν) hl.aemeasurable (f:=Real.exp) Real.continuous_exp.aestronglyMeasurable
    have Hμ := integral_map (μ:=μ) hl.aemeasurable (f:=Real.exp) Real.continuous_exp.aestronglyMeasurable
    rw [hsame l] at Hν
    exact Hν.symm.trans Hμ
  let D := inequalityCone ν μ
  have hfull : D=univ := by
    apply cone_of_exp (inequalityCone_closed ν μ)
    · intro l
      exact (he l).le
    · intro l
      change integralCLM ν (-expFunctional K l) ≤ integralCLM μ (-expFunctional K l)
      rw [map_neg,map_neg,he]
  exact inequalityCone_ne_univ ν μ hdiff hfull

/-- Exact rank-one integral characterization. The source K is compact convex,
measures are positive, finite, distinct, and the target may be any normed real
space (hence any Banach space). No noncompact-source assertion is made. -/
theorem rankOne_integral_characterization (oneDim : OneDimTheorem) (hK : IsCompact K)
    (_hKconv : Convex ℝ K) (ν μ : Measure K) [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (hdiff : ν≠μ) (hc : ∀ f : C(K,ℝ),ConvFun f→(∫ x,f x ∂ν)≤(∫ x,f x ∂μ))
    (hW : Convex ℝ W) (h : C(W,ℝ)) (ε : ℝ) (hε : 0<ε)
    (htest : ∀ f : C(K,ℝ),RankOneTest h ε f→(∫ x,f x ∂ν)≤(∫ x,f x ∂μ)) : ConvFun h := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  by_contra hn
  have H := rankOne_cone_full oneDim hK (inequalityCone_closed ν μ) hc hW h hn ε hε htest
  exact inequalityCone_ne_univ ν μ hdiff H

end
end Tabor
