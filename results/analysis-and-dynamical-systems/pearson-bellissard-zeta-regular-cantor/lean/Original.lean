import ComplexTrace
import Identity
open Set Filter Function Finset MeasureTheory MeasureTheory.Measure Metric
open scoped ENNReal Topology BigOperators
namespace PB
noncomputable section

-- The ordinary compact perfect ultrametric Cantor space (ultrametric balls
-- are clopen, so total disconnectedness is automatic).
def RegularCantorUltrametric (C : Type*) [MetricSpace C] : Prop :=
  Nonempty C ∧ IsCompact (Set.univ : Set C) ∧
  (∀ y : C,∀ ε : ℝ,0<ε→∃ z : C,z≠y ∧ dist y z<ε) ∧
  (∀ a b c : C,dist a c≤max (dist a b) (dist b c))

theorem rank_regular (x : ℕ→Ray) {s : ℝ} (hs : 0<s) :
    letI := rankMetric x hs
    RegularCantorUltrametric Ray := by
  letI := rankMetric x hs
  refine ⟨inferInstance,isCompact_univ,?_,δ_ultra x hs⟩
  intro y ε hε
  obtain ⟨n,hn⟩:= (eventually_atTop.mp ((weight_node_tendsto_zero x hs y).eventually (gt_mem_nhds hε)))
  let z := Function.update y n (!y n)
  have hz : z≠y := by
    intro he
    have hh := congrFun he n
    change Function.update y n (!y n) n=y n at hh
    cases h : y n <;> simp [h] at hh
  refine ⟨z,hz,?_⟩
  have hc : z∈PiNat.cylinder y n := PiNat.update_mem_cylinder _ _ _
  exact ((δ_le_weight_iff x hs y z n).mpr hc).trans_lt (hn n le_rfl)

theorem complex_series_abscissa (x : ℕ→Ray) {s : ℝ} (hs : 0<s) (z : ℂ) :
    Summable (fun v : Vertex=>‖Complex.exp (z*(Real.log (weight x s v):ℂ))‖) ↔ s<z.re := by
  have he (v : Vertex) : ‖Complex.exp (z*(Real.log (weight x s v):ℂ))‖=(weight x s v)^z.re := by
    rw [Complex.norm_exp,Real.rpow_def_of_pos (weight_pos x s v),Complex.mul_re]
    simp [mul_comm]
  simp_rw [he]
  exact weight_abscissa x hs _

-- The complete original counterexample, and the stronger prescribed law.
-- All assertions refer to the actual metric/boundary, not a rank model.
def Realizes (x : ℕ→Ray) (s : ℝ) (hs : 0<s) (ν : Measure Ray) : Prop :=
  letI := rankMetric x hs
  RegularCantorUltrametric Ray ∧
  HausdorffDim (Set.univ : Set Ray)=0 ∧
  upperBoxDim (rankMetric x hs)=ENNReal.ofReal s ∧
  (∀ z : ℂ,Summable (fun v : Vertex=>‖Complex.exp (z*(Real.log (weight x s v):ℂ))‖) ↔ s<z.re) ∧
  (∀ z : ℂ,s<z.re→spectralZetaComplex x s z=2*zetaComplexSeries (z/(s:ℂ))) ∧
  Nonempty (Choice x s) ∧
  Tendsto (fun t=>(t-s)*spectralZeta x s t) (𝓝[>]s) (𝓝 (2*s)) ∧
  (∀ (τ : Choice x s) (f : Ray→ℂ),Continuous f→
    Tendsto (fun t=>(↑(t-s):ℂ)*traceComplex x s t τ f) (𝓝[>]s) (𝓝 ((↑(2*s):ℂ)*(∫ y,f y ∂ν)))) ∧
  (∀ (τ : Choice x s) (f : Ray→ℂ),Continuous f→
    Tendsto (fun t=>traceComplex x s t τ f/(spectralZeta x s t:ℂ)) (𝓝[>]s) (𝓝 (∫ y,f y ∂ν)))

theorem realizes_generic (priorBox : BinaryBoxTheoremInput) {ν : Measure Ray} [IsProbabilityMeasure ν]
    {x : ℕ→Ray} {s : ℝ} (hs : 0<s) (hx : GenericSequence ν x) : Realizes x s hs ν := by
  letI := rankMetric x hs
  exact ⟨rank_regular x hs,hausdorff_dim_zero x hs,upper_box_eq priorBox x hs,
    complex_series_abscissa x hs,(fun z _=>spectralZetaComplex_eq x s z),choice_exists x hs,
    spectral_residue AbelBridge.residue_one x hs,fun τ f hf=>complex_residue_trace hs hx τ f hf,
    fun τ f hf=>complex_trace_limit hs hx τ f hf⟩

theorem prescribed_measure (priorBox : BinaryBoxTheoremInput) (priorEmp : VaradarajanInput)
    {s : ℝ} (hs : 0<s) (ν : Measure Ray) [IsProbabilityMeasure ν] :
    ∃ x : ℕ→Ray,Realizes x s hs ν := by
  obtain ⟨x,hx⟩ := priorEmp ν inferInstance
  exact ⟨x,realizes_generic priorBox hs hx⟩

-- The yes/no original does not require the empirical representation input.
theorem original_dimension_counterexample (priorBox : BinaryBoxTheoremInput) {s : ℝ} (hs : 0<s) :
    ∃ (x : ℕ→Ray) (y : Ray),Realizes x s hs (Measure.dirac y) := by
  let y : Ray := fun _=>false
  exact ⟨fun _=>y,y,realizes_generic priorBox hs (generic_constant y)⟩

-- Classical Michon correspondence, precisely the structural consequence
-- of Pearson–Bellissard, Prop. 6 and least common prefix Prop. 3.
-- The input has no Hausdorff or density comparison conclusions.
def MichonInput (C : Type*) [MetricSpace C] : Prop :=
  RegularCantorUltrametric C→Nonempty (CylinderSystem C)

theorem original_density_question {C : Type*} [MetricSpace C] [MeasurableSpace C] [BorelSpace C]
    (priorTree : MichonInput C) (hC : RegularCantorUltrametric C)
    (μ : Measure C) [IsProbabilityMeasure μ] {s : ℝ} (hs : 0<s) :
    ∃ T : CylinderSystem C,
      ((μH[s] : Measure C).restrict (Epos T μ s)=
        (μ.restrict (Epos T μ s)).withDensity (fun x=>(L T μ s x)⁻¹)) ∧
      (μH[s] : Measure C) {x | L T μ s x=∞}=0 ∧
      ((0<(μH[s] : Measure C) (Set.univ : Set C) ∧
        (μH[s] : Measure C) (Set.univ : Set C)<∞ ∧
        μ=((μH[s] : Measure C) (Set.univ : Set C))⁻¹•(μH[s] : Measure C)) ↔
      (∃ c : ℝ≥0∞,0<c ∧ c<∞ ∧ μ {x | L T μ s x≠c}=0 ∧
        (μH[s] : Measure C) {x | L T μ s x=0}=0)) := by
  letI : CompactSpace C := ⟨hC.2.1⟩
  letI : OuterRegular μ := inferInstance
  obtain ⟨T⟩ := priorTree hC
  exact ⟨T,density_restrict T μ hs,infinite_density_null T μ,normalized_Hausdorff_iff T μ hs⟩

#print axioms rank_regular
#print axioms complex_series_abscissa
#print axioms prescribed_measure
#print axioms original_dimension_counterexample
#print axioms original_density_question
end
end PB
