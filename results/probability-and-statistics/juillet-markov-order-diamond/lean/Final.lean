import Statements
import ShadowMeasure
import Submeasure

open BigOperators MeasureTheory Set Filter
namespace JuilletDiamond
noncomputable section
set_option linter.unusedSimpArgs false
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {I : Type} [Fintype I]

theorem atomic_endpoint_pos_iff (v w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (r : ℝ) :
    0 < atomicLaw v w {r} ↔ ∃ i, 0 < w i ∧ v i = r := by
  constructor
  · intro hp
    by_contra hn
    rw [atomicLaw_apply _ _ hw (measurableSet_singleton _)] at hp
    have hpos := ENNReal.ofReal_pos.mp hp
    have hzero : (∑ i, if v i ∈ ({r} : Set ℝ) then w i else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      by_cases he : v i=r
      · have hz : w i = 0 := by
          by_contra hne
          exact hn ⟨i,lt_of_le_of_ne (hw i) (Ne.symm hne),he⟩
        simp [he,hz]
      · simp [he]
    exact (not_lt_of_ge (le_of_eq hzero)) hpos
  · exact atomic_endpoint_pos v w hw

/-- All measures satisfying the source's shadow characterization have
the calculated endpoints, without assuming that their atom weights were
given in the original slot representation. -/
theorem actualShadow_interval_unique {x y q l u : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hq0 : 0 < q) (hq1 : q ≤ 1) {η : Measure ℝ}
    (h : ActualShadowCertificate (mixLaw x y) η q l u) :
    l = qLower x y q ∧ u = qUpper x y q := by
  rcases h with ⟨hdom,hmass,hi,hmean,hAE,hL,hU,⟨a,b,ha,hb,hEq⟩⟩
  let v := mixVal x y
  let w := fullW x y
  let r := subWeights v w η
  have hw : ∀ i, 0 ≤ w i := mix_weights_nonneg hx (hx.trans hxy)
  have hws : ∑ i, w i = 1 := shadowW_sum hx (hx.trans hxy)
  have hrepr : η = atomicLaw v r := subWeights_representation v w hw hws hdom
  have hbound : ∀ i, 0 ≤ r i ∧ r i ≤ w i := atomWeights_le v w hw hws hdom
  have hn : ∀ i, 0 ≤ r i := fun i => (hbound i).1
  apply shadow_interval_unique hx hxy hq0 hq1 (w := r)
  refine ⟨hbound, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrepr,atomicLaw_apply _ _ hn MeasurableSet.univ] at hmass
    simp only [mem_univ,if_true] at hmass
    have hh := congrArg ENNReal.toReal hmass
    rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => hn i),
      ENNReal.toReal_ofReal hq0.le] at hh
    exact hh
  · change (∫ z, id z ∂η) = 0 at hmean
    rw [hrepr,atomicLaw_eq_atomicMeasure,atomicMeasure_integral _ _ hn] at hmean
    simpa [mul_comm] using hmean
  · intro i hp
    have hpos : 0 < η {v i} := by
      rw [hrepr]
      exact atomic_endpoint_pos v r hn ⟨i,hp,rfl⟩
    by_contra hh
    have hnull : η (Icc l u)ᶜ = 0 := ae_iff.mp hAE
    have hz : η {v i} = 0 := measure_mono_null (by simpa using hh) hnull
    rw [hz] at hpos
    exact (lt_irrefl _ hpos)
  · rw [hrepr] at hL
    exact (atomic_endpoint_pos_iff v r hn l).mp hL
  · rw [hrepr] at hU
    exact (atomic_endpoint_pos_iff v r hn u).mp hU
  · intro i hl hu
    have hpoint : η {v i} = atomicLaw v w {v i} := by
      have he : ({v i}:Set ℝ) ∩ Ioo l u = {v i} := by
        ext t; simp; intro ht; subst t; exact ⟨hl,hu⟩
      rw [hEq,Measure.add_apply,Measure.add_apply,Measure.restrict_apply (measurableSet_singleton _),
        he,Measure.smul_apply,Measure.smul_apply,
        Measure.dirac_apply' l (measurableSet_singleton _), Measure.dirac_apply' u (measurableSet_singleton _)]
      change _ = mixLaw x y {v i}
      have hnl : l ≠ v i := ne_of_lt hl
      have hnu : u ≠ v i := ne_of_gt hu
      simp [indicator_apply, hnl, hnu]
    exact subWeights_full v w hw i (congrArg ENNReal.toReal hpoint)

/-- The literal q-interval inclusion order on centered probability laws,
using Equation (3) and its full-mass support interval. The interval
at q=0 is the conventional [0,0], so only positive q needs a shadow
certificate. -/
def DiatomicOrder (μ ν : Measure ℝ) : Prop :=
  ∀ q : ℝ, 0 < q → q ≤ 1 →
    ∃ (η ξ : Measure ℝ) (l u l' u' : ℝ),
      ActualShadowCertificate μ η q l u ∧ ActualShadowCertificate ν ξ q l' u' ∧
      l' ≤ l ∧ u ≤ u'

theorem diatomic_mix_order {x y x' y' : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hx' : 0 ≤ x') (hxy' : x' ≤ y') (hxx' : x ≤ x') (hyy' : y ≤ y') :
    DiatomicOrder (mixLaw x y) (mixLaw x' y') := by
  intro q hq hq'
  exact ⟨qShadow x y q,qShadow x' y' q,
    qLower x y q,qUpper x y q,qLower x' y' q,qUpper x' y' q,
    shadow_measure_certificate hx hxy hq hq',
    shadow_measure_certificate hx' hxy' hq hq',
    q_interval_nested hx hxy hxx' hyy'⟩

theorem dc_square_order_actual {s t s' t' : ℝ} (hs : UnitInterval s) (ht : UnitInterval t)
    (hs' : UnitInterval s') (ht' : UnitInterval t') (hss : s ≤ s') (htt : t ≤ t') :
    DiatomicOrder (DCSquare s t) (DCSquare s' t') :=
  diatomic_mix_order hs.1 (by linarith [hs.2,ht.1]) hs'.1
    (by linarith [hs'.2,ht'.1]) hss (by linarith)

theorem stochastic_diamond_order :
    StochasticOrder S0 S1 ∧ StochasticOrder S0 S2 ∧
      StochasticOrder S1 S3 ∧ StochasticOrder S2 S3 ∧ StochasticOrder S0 S3 := by
  have h0 : UnitInterval 0 := by constructor <;> norm_num
  have h1 : UnitInterval 1 := by constructor <;> norm_num
  rw [← S_corners.1, ← S_corners.2.1, ← S_corners.2.2.1, ← S_corners.2.2.2]
  exact ⟨square_stochastic h0 h0 h1 h0 zero_le_one le_rfl,
    square_stochastic h0 h0 h0 h1 le_rfl zero_le_one,
    square_stochastic h1 h0 h1 h1 le_rfl zero_le_one,
    square_stochastic h0 h1 h1 h1 zero_le_one le_rfl,
    square_stochastic h0 h0 h1 h1 zero_le_one zero_le_one⟩

theorem diatomic_diamond_order :
    DiatomicOrder M0 M1 ∧ DiatomicOrder M0 M2 ∧
      DiatomicOrder M1 M3 ∧ DiatomicOrder M2 M3 ∧ DiatomicOrder M0 M3 := by
  have h0 : UnitInterval 0 := by constructor <;> norm_num
  have h1 : UnitInterval 1 := by constructor <;> norm_num
  rw [← M_corners.1, ← M_corners.2.1, ← M_corners.2.2.1, ← M_corners.2.2.2]
  exact ⟨dc_square_order_actual h0 h0 h1 h0 zero_le_one le_rfl,
    dc_square_order_actual h0 h0 h0 h1 le_rfl zero_le_one,
    dc_square_order_actual h1 h0 h1 h1 le_rfl zero_le_one,
    dc_square_order_actual h0 h1 h1 h1 zero_le_one le_rfl,
    dc_square_order_actual h0 h0 h1 h1 zero_le_one zero_le_one⟩

local instance (priority := 2000) jointMeasFinal (O A B Z : Type) :
    MeasurableSpace (JointSpace O A B Z) := ⊤

/-- The witness processes on their concrete finite measurable spaces
have exactly the probability measures named in the questions. -/
theorem stochastic_exact_law_realization :
    IsProbabilityMeasure (tableMeasure sWitness) ∧
    Measure.map sP.X (tableMeasure sWitness) = S0 ∧
    Measure.map sQ.X (tableMeasure sWitness) = S1 ∧
    Measure.map sR.X (tableMeasure sWitness) = S2 ∧
    Measure.map sS.X (tableMeasure sWitness) = S3 ∧
    DiamondIncreasingReal (tableMeasure sWitness) sP.X sQ.X sR.X sS.X := by
  rcases stochastic_actual_realization with ⟨hp,ho,ha,hb,hz,hi⟩
  letI : IsProbabilityMeasure (tableMeasure sWitness) := hp
  refine ⟨hp,?_,?_,?_,?_,hi⟩
  · rw [S0_eq]; exact sP.map_eq_atomicLaw _ (fun _ => by norm_num) ho
  · rw [S1_eq]; apply sQ.map_eq_atomicLaw (fun (_ : Fin 1) => (1:ℝ)) (fun _ => by norm_num)
    intro i; fin_cases i; exact ha
  · rw [S2_eq]; exact sR.map_eq_atomicLaw _ (fun _ => by norm_num) hb
  · rw [S3_eq]; exact sS.map_eq_atomicLaw _ (fun _ => by norm_num) hz

theorem martingale_exact_law_realization :
    IsProbabilityMeasure (tableMeasure mWitness) ∧
    Measure.map mP.X (tableMeasure mWitness) = M0 ∧
    Measure.map mQ.X (tableMeasure mWitness) = M1 ∧
    Measure.map mR.X (tableMeasure mWitness) = M2 ∧
    Measure.map mS.X (tableMeasure mWitness) = M3 ∧
    DiamondMartingaleReal (tableMeasure mWitness) mP.X mQ.X mR.X mS.X ∧
    (∀ E : Set ℝ, MeasurableSet E →
       (∫ ω in mP.X ⁻¹' E, (mS.X ω-mP.X ω : ℝ) ∂tableMeasure mWitness) = 0) := by
  rcases martingale_actual_realization with ⟨hp,ho,ha,hb,hz,hM⟩
  letI : IsProbabilityMeasure (tableMeasure mWitness) := hp
  exact ⟨hp,(mP.map_eq_atomicLaw _ po_nonneg ho).trans M0_eq.symm,
    (mQ.map_eq_atomicLaw _ pa_nonneg ha).trans M1_eq.symm,
    (mR.map_eq_atomicLaw _ pb_nonneg hb).trans M2_eq.symm,
    (mS.map_eq_atomicLaw _ pz_nonneg hz).trans M3_eq.symm,
    hM,naturalMartingale_origin_terminal mP mQ mR mS hM⟩

/-- The extension is a family of probability laws at every point of the
square, not just at the four times. -/
theorem stochastic_square_probability (s t : ℝ) :
    IsProbabilityMeasure (TwoLaw (lower s t) (upper s t)) :=
  atomicMeasure_probability _ _ (fun _ => by norm_num) (by norm_num [Fin.sum_univ_two])

theorem dc_square_probability {s t : ℝ} (hs : UnitInterval s) (ht : UnitInterval t) :
    IsProbabilityMeasure (DCSquare s t) :=
  mix_probability hs.1 (by linarith [ht.1])

theorem dc_square_centered {s t : ℝ} (hs : UnitInterval s) (ht : UnitInterval t) :
    Integrable id (DCSquare s t) ∧ (∫ r, r ∂DCSquare s t) = 0 := by
  let v := mixVal s (1+3*t)
  let w := fullW s (1+3*t)
  have hn := mix_weights_nonneg hs.1 (show 0 ≤ 1+3*t by linarith [ht.1])
  change Integrable id (atomicMeasure v w) ∧ (∫ r, id r ∂atomicMeasure v w) = 0
  refine ⟨atomicMeasure_integrable v w id, ?_⟩
  rw [atomicMeasure_integral v w hn]
  simpa [v,w,fullW,mul_comm] using shadowW_mean s (1+3*t) 1

#print axioms stochastic_square_probability
#print axioms dc_square_probability
#print axioms dc_square_centered
#print axioms actualShadow_interval_unique
#print axioms stochastic_diamond_order
#print axioms diatomic_diamond_order
#print axioms stochastic_exact_law_realization
#print axioms martingale_exact_law_realization
#print axioms dc_square_order_actual
end
end JuilletDiamond

