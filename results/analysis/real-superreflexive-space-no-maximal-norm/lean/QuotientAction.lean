import Comparison

noncomputable section
namespace MaximalNorm

open scoped Quaternion

variable {E Z B : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedRing B] [NormedAlgebra ℂ B] [NormOneClass B]

abbrev G (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  IsoSubgroup (referenceNorm : EqNorm E)

def realRep (d : ComparisonData E Z B) : G E →* ℍˣ :=
  (Units.map d.realQ.q.toMonoidHom).comp (IsoSubgroup referenceNorm).subtype

def complexRep (d : ComparisonData E Z B) : G E →* (COp Z)ˣ :=
  (Units.map d.cx.toMonoidHom).comp (IsoSubgroup referenceNorm).subtype

def quotientRep (d : ComparisonData E Z B) : G E →* Bˣ :=
  (Units.map d.pi.toMonoidHom).comp (complexRep d)

def realVal (d : ComparisonData E Z B) : G E →* ℍ :=
  (Units.coeHom ℍ).comp (realRep d)

def complexVal (d : ComparisonData E Z B) : G E →* COp Z :=
  (Units.coeHom (COp Z)).comp (complexRep d)

def quotientVal (d : ComparisonData E Z B) : G E →* B :=
  (Units.coeHom B).comp (quotientRep d)

lemma realVal_eq (d : ComparisonData E Z B) (u : G E) :
    realVal d u = d.realQ.q (isoVal referenceNorm u) := rfl
lemma complexVal_eq (d : ComparisonData E Z B) (u : G E) :
    complexVal d u = d.cx (isoVal referenceNorm u) := rfl
lemma quotientVal_eq (d : ComparisonData E Z B) (u : G E) :
    quotientVal d u = d.pi (d.cx (isoVal referenceNorm u)) := rfl

lemma realVal_unit (d : ComparisonData E Z B) (u : G E) : ‖realVal d u‖=1 := by
  let L : Op E →L[ℝ] ℍ := ⟨d.realQ.q.toLinearMap,d.realQ.continuous_q⟩
  apply norm_unit_of_bounded_powers (realRep d u) ‖L‖
  intro n
  rw [← map_zpow]
  change ‖L (isoVal referenceNorm (u^n))‖ ≤ ‖L‖
  calc
    ‖L (isoVal referenceNorm (u^n))‖ ≤ ‖L‖ * ‖isoVal referenceNorm (u^n)‖ := L.le_opNorm _
    _ ≤ ‖L‖ := by simpa using mul_le_mul_of_nonneg_left (reference_iso_bound (u^n)) (norm_nonneg L)

def quaternionRep (d : ComparisonData E Z B) : G E →* UQuat where
  toFun u := ⟨realRep d u, realVal_unit d u⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

lemma quaternionRep_continuous (d : ComparisonData E Z B) : Continuous (quaternionRep d) := by
  apply continuous_induced_rng.2
  change Continuous (realRep d)
  apply Continuous.of_coeHom_comp
  exact d.realQ.continuous_q.comp (isoVal_continuous _)

lemma complexRep_powers (d : ComparisonData E Z B) (u : G E) (n:ℤ) :
    ‖((complexRep d u ^ n : (COp Z)ˣ):COp Z)‖ ≤ 1 := by
  rw [← map_zpow]
  change ‖d.cx (isoVal referenceNorm (u^n))‖ ≤ 1
  rw [d.cx_norm]
  exact reference_iso_bound _

lemma quotientRep_powers (d : ComparisonData E Z B) (u : G E) (n:ℤ) :
    ‖((quotientRep d u ^ n : Bˣ):B)‖ ≤ 1 := by
  rw [← map_zpow]
  change ‖d.pi (d.cx (isoVal referenceNorm (u^n)))‖ ≤ 1
  exact (d.pi_contract _).trans (by rw [d.cx_norm]; exact reference_iso_bound _)

lemma quotientVal_powers (d : ComparisonData E Z B) (u : G E) (n:ℕ) :
    ‖quotientVal d u ^ n‖ ≤ 1 := by
  change ‖((quotientRep d u : Bˣ):B)^n‖ ≤ 1
  simpa using quotientRep_powers d u (n:ℤ)

lemma quotientVal_bound (d : ComparisonData E Z B) (u : G E) :
    ‖quotientVal d u‖ ≤ 1 := by simpa using quotientVal_powers d u 1

lemma quotientVal_single (d : ComparisonData E Z B) (hFred : SSParametrix Z)
    (hFS : FiniteSpectrumLaw B) (u : G E) :
    ‖quotientVal d u - 1‖ ≤ 5 * ‖realVal d u - 1‖ := by
  let q := realVal d u
  have hq : ‖q‖=1 := realVal_unit d u
  have hs : spectrum ℂ (quotientVal d u) ⊆ {rootPlus q,rootMinus q} :=
    quotient_spectrum_two_roots d hFred _ hq
  have hf : (spectrum ℂ (quotientVal d u)).Finite :=
    ((Set.finite_singleton (rootMinus q)).insert (rootPlus q)).subset hs
  obtain ⟨D⟩ := hFS (quotientRep d u) hf ⟨1,quotientRep_powers d u⟩
  exact spectral_quaternion_bound _ q hq (quotientVal_powers d u) D hs

theorem quotientVal_lipschitz (d : ComparisonData E Z B) (hFred : SSParametrix Z)
    (hFS : FiniteSpectrumLaw B) (u v : G E) :
    ‖quotientVal d u - quotientVal d v‖ ≤ 5 * ‖realVal d u - realVal d v‖ := by
  let w := u*v⁻¹
  have hw : w*v=u := by simp [w]
  have hb : (quotientVal d w - 1) * quotientVal d v =
      quotientVal d u - quotientVal d v := by
    rw [sub_mul,one_mul,← map_mul,hw]
  have hq : (realVal d w - 1)*realVal d v = realVal d u-realVal d v := by
    rw [sub_mul,one_mul,← map_mul,hw]
  rw [← hb,← hq,norm_mul (realVal d w - 1) (realVal d v),realVal_unit d v,mul_one]
  calc
    ‖(quotientVal d w - 1) * quotientVal d v‖ ≤ ‖quotientVal d w - 1‖ * ‖quotientVal d v‖ :=
      norm_mul_le _ _
    _ ≤ ‖quotientVal d w - 1‖ := by simpa using mul_le_mul_of_nonneg_left (quotientVal_bound d v) (norm_nonneg _)
    _ ≤ 5 * ‖realVal d w - 1‖ := quotientVal_single d hFred hFS w

lemma actual_complex_decomposition [CompleteSpace Z] (d : ComparisonData E Z B)
    (hFred : SSParametrix Z) (hBoundary : BoundaryFredholmLaw d)
    (hFR : FRSpectralLaw Z) (hNo : NoUnconditional (𝕜:=ℂ) (V:=Z))
    (hCircle : SpectrumCircleLaw Z) (hFS : FiniteSpectrumLaw (COp Z))
    (u : G E) : Nonempty (SpectralDecomposition (complexVal d u)) := by
  have hc : spectrum ℂ (complexVal d u) ⊆ Metric.sphere (0:ℂ) 1 :=
    hCircle (complexRep d u) ⟨1,complexRep_powers d u⟩
  have hnorm : ‖complexVal d u‖≤1 := by
    change ‖((complexRep d u : (COp Z)ˣ):COp Z)‖ ≤ 1
    simpa using complexRep_powers d u 1
  have hf := actual_spectrum_finite d hFred hBoundary hFR hNo (isoVal referenceNorm u)
    (realVal_unit d u) hnorm hc
  exact hFS (complexRep d u) hf ⟨1,complexRep_powers d u⟩

/-- FR Theorem 6.4: applying it to the bounded cyclic group in GL_in, using
that strictly singular operators are inessential. -/
def FRFinitaryLaw (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  NoUnconditional (𝕜:=ℝ) (V:=E) →
  ∀ u : G E, StrictSingular (isoVal referenceNorm u - 1) →
    FinRank (isoVal referenceNorm u - 1)

lemma kernel_finite_rank (d : ComparisonData E Z B) (hFR : FRFinitaryLaw E)
    (hNo : NoUnconditional (𝕜:=ℝ) (V:=E))
    (u : G E) (hu : realVal d u = 1) : FinRank (isoVal referenceNorm u - 1) := by
  apply hFR hNo u
  apply (d.realQ.ker_eq _).1
  rw [map_sub,map_one,← realVal_eq,hu,sub_self]

end MaximalNorm

