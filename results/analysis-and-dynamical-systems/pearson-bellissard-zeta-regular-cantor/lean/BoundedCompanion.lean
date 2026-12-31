import CountResidue
open Set Filter Function Finset MeasureTheory MeasureTheory.Measure Metric
open scoped ENNReal Topology BigOperators
namespace PB
noncomputable section
variable {C : Type*} [MetricSpace C] [MeasurableSpace C] [BorelSpace C]
variable (T : CylinderSystem C) (μ : Measure C) {s R : ℝ} [IsProbabilityMeasure μ] [OuterRegular μ]

theorem bounded_branching_domination (hs : 0<s) (hR : 0<R)
    (τ : TreeChoice T) (hLaw : ZetaLaw T μ τ s R)
    {D : ℕ} (hD : 2≤D) (hdeg : AtMostChildren T D) (prior : BranchCountingInput T) :
    ∀ A : Set C,(μH[s] : Measure C) A≤ENNReal.ofReal (((D-1:ℕ):ℝ)*R/s)*μ A := by
  let d : ℝ := ((D-1:ℕ):ℝ)
  have hd : 0<d := by unfold d; exact_mod_cast (show 0<D-1 by omega)
  have hdpos : 0≤d*R/s := by positivity
  apply cylinder_domination T μ (ENNReal.ofReal (d*R/s)) ENNReal.ofReal_ne_top
  intro i
  by_contra! h
  obtain ⟨a,hal,har⟩:=exists_between h
  have haf : a<∞ := har.trans_le le_top
  have ha0 : 0<a := zero_le.trans_lt hal
  let A := a.toReal
  have hA : 0<A := ENNReal.toReal_pos ha0.ne' haf.ne
  obtain ⟨r,hr,hcnt⟩:=eventual_count_lower T hs i har hD hdeg prior
  have hS (t : ℝ) (ht : s<t) : Summable (fun j=>(descWeight T i j)^t) := by
    apply Summable.of_nonneg_of_le (fun j=>Real.rpow_nonneg (descWeight_nonneg T i j) _) _ (hLaw.1 t ht)
    intro j
    unfold descWeight
    split_ifs
    · rfl
    · rw [Real.zero_rpow (hs.trans ht).ne']
      exact Real.rpow_nonneg (weightReal_pos T j).le _
  have hlim := descent_residue T hs μ τ hR hLaw i
  have hc : ∃ r>0,∀ ρ,0<ρ→ρ<r→
      {j | ρ<descWeight T i j}.Finite ∧
      A≤(1+d*({j | ρ<descWeight T i j}.ncard:ℝ))*ρ^s := by
    refine ⟨r,hr,fun ρ hρ hρr=>⟨(prior D hD hdeg i ρ hρ).1,?_⟩⟩
    have hh := hcnt ρ hρ hρr
    have hf : (↑(1+(D-1)*(above T i ρ).ncard):ℝ≥0∞)*(ENNReal.ofReal ρ)^s<∞ :=
      ENNReal.mul_lt_top (ENNReal.natCast_lt_top _)
        (lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_ne_zero (ENNReal.ofReal_pos.mpr hρ).ne' ENNReal.ofReal_ne_top))
    have hh' := ENNReal.toReal_mono hf.ne hh
    rw [ENNReal.toReal_mul,←ENNReal.toReal_rpow,ENNReal.toReal_ofReal hρ.le] at hh'
    rw [ENNReal.toReal_natCast,Nat.cast_add,Nat.cast_mul] at hh'
    norm_num only [Nat.cast_one] at hh'
    exact hh'
  have hb := count_to_residue (descWeight T i) (descWeight_nonneg T i) hs hA.le hd hS hlim hc
  change A≤d*(R*(μ (T.cyl i)).toReal)/s at hb
  have hfin : μ (T.cyl i)≠∞ := measure_ne_top _ _
  have hco : a≤ENNReal.ofReal (d*R/s)*μ (T.cyl i) := by
    rw [←ENNReal.ofReal_toReal haf.ne,←ENNReal.ofReal_toReal hfin,
      ←ENNReal.ofReal_mul hdpos]
    apply ENNReal.ofReal_le_ofReal
    convert hb using 1
    ring
  exact not_lt_of_ge hco hal

theorem bounded_branching_criterion (hs : 0<s) (hR : 0<R)
    (τ : TreeChoice T) (hLaw : ZetaLaw T μ τ s R)
    {D : ℕ} (hD : 2≤D) (hdeg : AtMostChildren T D) (prior : BranchCountingInput T) :
    (0<(μH[s] : Measure C) (Set.univ : Set C) ∧
      (μH[s] : Measure C) (Set.univ : Set C)<∞ ∧
      μ=((μH[s] : Measure C) (Set.univ : Set C))⁻¹•(μH[s] : Measure C)) ↔
      (∃ c : ℝ≥0∞,0<c ∧ c<∞ ∧ μ {x | L T μ s x≠c}=0) :=
  finite_domination_criterion T μ ENNReal.ofReal_ne_top hs
    (bounded_branching_domination T μ hs hR τ hLaw hD hdeg prior)

#print axioms bounded_branching_domination
#print axioms bounded_branching_criterion
end
end PB
