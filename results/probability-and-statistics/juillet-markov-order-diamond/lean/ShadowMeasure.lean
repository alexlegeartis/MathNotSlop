import Coupling

open BigOperators MeasureTheory Set Filter
namespace JuilletDiamond
noncomputable section
set_option linter.unusedSimpArgs false
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {I : Type} [Fintype I]

def leftMass (v w : I → ℝ) (l : ℝ) : ℝ := ∑ i, if v i=l then w i else 0
def rightMass (v w : I → ℝ) (l u : ℝ) : ℝ :=
  ∑ i, if l≠u ∧ v i=u then w i else 0

theorem leftMass_nonneg (v w : I → ℝ) (l : ℝ) (hw : ∀ i, 0 ≤ w i) :
    0 ≤ leftMass v w l := Finset.sum_nonneg fun i _ => by split <;> simp [hw]
theorem rightMass_nonneg (v w : I → ℝ) (l u : ℝ) (hw : ∀ i, 0 ≤ w i) :
    0 ≤ rightMass v w l u := Finset.sum_nonneg fun i _ => by split <;> simp [hw]

theorem leftMass_dirac_apply (v w : I → ℝ) (l : ℝ) {E : Set ℝ}
    (hE : MeasurableSet E) :
    (ENNReal.ofReal (leftMass v w l) • Measure.dirac l) E =
      ENNReal.ofReal (∑ i, if v i=l ∧ v i∈E then w i else 0) := by
  rw [Measure.smul_apply, Measure.dirac_apply' l hE]
  by_cases h : l ∈ E
  · simp [indicator_apply, h, smul_eq_mul, leftMass]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases h' : v i=l <;> simp [h',h]
  · simp [indicator_apply, h]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro i _
    by_cases h' : v i=l <;> simp [h',h]

theorem rightMass_dirac_apply (v w : I → ℝ) (l u : ℝ) {E : Set ℝ}
    (hE : MeasurableSet E) :
    (ENNReal.ofReal (rightMass v w l u) • Measure.dirac u) E =
      ENNReal.ofReal (∑ i, if l≠u ∧ v i=u ∧ v i∈E then w i else 0) := by
  rw [Measure.smul_apply, Measure.dirac_apply' u hE]
  by_cases h : u ∈ E
  · simp [indicator_apply, h, smul_eq_mul, rightMass]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases h' : v i=u <;> simp [h',h]
  · simp [indicator_apply, h]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro i _
    by_cases h' : v i=u <;> simp [h',h]

/-- Every finite atomwise interval certificate yields the literal Eq. (3)
identity of measures used in Juillet's definition, including a coincident
endpoint. -/
theorem atomic_interval_eq3 (v w ηw : I → ℝ) (l u : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hη : ∀ i, 0 ≤ ηw i)
    (hs : ∀ i, 0 < ηw i → l ≤ v i ∧ v i ≤ u)
    (hint : ∀ i, l < v i → v i < u → ηw i = w i) :
    atomicLaw v ηw = (atomicLaw v w).restrict (Ioo l u) +
      ENNReal.ofReal (leftMass v ηw l) • Measure.dirac l +
      ENNReal.ofReal (rightMass v ηw l u) • Measure.dirac u := by
  apply Measure.ext
  intro E hE
  rw [atomicLaw_apply _ _ hη hE, Measure.add_apply, Measure.add_apply,
     Measure.restrict_apply hE, atomicLaw_apply _ _ hw (hE.inter measurableSet_Ioo),
     leftMass_dirac_apply _ _ _ hE, rightMass_dirac_apply _ _ _ _ hE]
  have h1 : 0 ≤ ∑ i, if v i ∈ E ∩ Ioo l u then w i else 0 :=
    Finset.sum_nonneg fun i _ => by split <;> simp [hw]
  have h2 : 0 ≤ ∑ i, if v i=l ∧ v i∈E then ηw i else 0 :=
    Finset.sum_nonneg fun i _ => by split <;> simp [hη]
  have h3 : 0 ≤ ∑ i, if l≠u ∧ v i=u ∧ v i∈E then ηw i else 0 :=
    Finset.sum_nonneg fun i _ => by split <;> simp [hη]
  apply (ENNReal.toReal_eq_toReal_iff' ENNReal.ofReal_ne_top (by simp [ENNReal.add_ne_top])).mp
  rw [ENNReal.toReal_add (by simp [ENNReal.add_ne_top]) ENNReal.ofReal_ne_top,
    ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
  simp (disch := first | positivity | exact Finset.sum_nonneg fun i _ => by split <;> first | exact hw i | exact hη i | exact le_rfl) only [ENNReal.toReal_ofReal]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases he : v i∈E
  · by_cases hInt : l < v i ∧ v i < u
    · have hL : ¬ v i=l := ne_of_gt hInt.1
      have hU : ¬ v i=u := ne_of_lt hInt.2
      simp [he, hInt, hL, hU, hint i hInt.1 hInt.2]
    · by_cases hL : v i=l
      · have htt : ¬ (l≠u ∧ v i=u) := by
          intro hh
          exact hh.1 (hL.symm.trans hh.2)
        simp [he, hInt, hL, htt]
        by_cases hlu : l=u <;> simp [hlu]
      · by_cases hU : v i=u
        · have hlu : l≠u := by intro hh; exact hL (hU.trans hh.symm)
          simp [he,hInt,hL,hU,hlu,Ne.symm hlu]
        · have hzero : ηw i=0 := by
            by_contra hn
            have hp : 0 < ηw i := lt_of_le_of_ne (hη i) (Ne.symm hn)
            have hh := hs i hp
            exact hInt ⟨lt_of_le_of_ne hh.1 (Ne.symm hL), lt_of_le_of_ne hh.2 hU⟩
          simp [he,hInt,hL,hU,hzero]
  · simp [he]

theorem atomic_endpoint_pos (v w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    {r : ℝ} (h : ∃ i, 0 < w i ∧ v i = r) :
    0 < atomicLaw v w {r} := by
  rcases h with ⟨i,hi,hr⟩
  rw [atomicLaw_apply _ _ hw (measurableSet_singleton _)]
  apply ENNReal.ofReal_pos.mpr
  have hh : w i ≤ ∑ j, if v j ∈ ({r} : Set ℝ) then w j else 0 := by
    calc
      w i = (if v i ∈ ({r} : Set ℝ) then w i else 0) := by simp [hr]
      _ ≤ _ := Finset.single_le_sum (f := fun j : I => if v j ∈ ({r} : Set ℝ) then w j else 0)
        (fun j _ => by split <;> simp [hw]) (Finset.mem_univ i)
  exact hi.trans_le hh

def qShadow (x y q : ℝ) : Measure ℝ := atomicLaw (mixVal x y) (shadowW x y q)

/-- A measure-theoretic version of the finite certificate:
submeasure, total mass, zero mean, exact smallest support interval and
the explicit Eq. (3) measure identity. -/
def ActualShadowCertificate (μ η : Measure ℝ) (q l u : ℝ) : Prop :=
  η ≤ μ ∧ η univ = ENNReal.ofReal q ∧ Integrable id η ∧
  (∫ r, r ∂η) = 0 ∧ (∀ᵐ r ∂η, r ∈ Icc l u) ∧
  0 < η {l} ∧ 0 < η {u} ∧
  ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
    η = μ.restrict (Ioo l u) + ENNReal.ofReal a • Measure.dirac l +
       ENNReal.ofReal b • Measure.dirac u

theorem shadow_measure_certificate {x y q : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ActualShadowCertificate (mixLaw x y) (qShadow x y q) q
      (qLower x y q) (qUpper x y q) := by
  rcases shadowW_certificate hx hxy hq0 hq1 with
    ⟨hb,hm,hmn,hs,hl,hu,hint⟩
  let v := mixVal x y
  let w := shadowW x y q
  let w' := fullW x y
  let l := qLower x y q
  let u := qUpper x y q
  have hn : ∀ i, 0 ≤ w i := fun i => (hb i).1
  have hn' : ∀ i, 0 ≤ w' i := mix_weights_nonneg hx (hx.trans hxy)
  change ActualShadowCertificate (atomicLaw v w') (atomicLaw v w) q l u
  refine ⟨atomicMeasure_le v w w' hn (fun i => (hb i).2), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [atomicLaw_apply v w hn MeasurableSet.univ]
    simp [hm, w]
  · exact atomicMeasure_integrable v w id
  · change (∫ r, id r ∂atomicMeasure v w) = 0
    rw [atomicMeasure_integral v w hn]
    simpa [mul_comm] using hmn
  · exact atomicMeasure_ae v w hn measurableSet_Icc (fun i hi => hs i hi)
  · exact atomic_endpoint_pos v w hn hl
  · exact atomic_endpoint_pos v w hn hu
  · exact ⟨leftMass v w l, rightMass v w l u, leftMass_nonneg v w l hn,
       rightMass_nonneg v w l u hn, atomic_interval_eq3 v w' w l u hn' hn hs hint⟩

#print axioms atomic_interval_eq3
#print axioms shadow_measure_certificate
end
end JuilletDiamond

