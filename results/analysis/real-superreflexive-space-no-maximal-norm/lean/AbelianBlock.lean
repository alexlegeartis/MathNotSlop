import ComplexRotation

noncomputable section
namespace MaximalNorm

open Topology Set
open scoped Quaternion

variable {V Z B : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedRing B] [NormedAlgebra ℂ B] [NormOneClass B]

/-- Ensures the comparison map is the genuine complexification on V × V
rather than an arbitrary isometric algebra embedding. -/
structure ComplexificationRealization (d : ComparisonData V Z B) where
  pair : (V × V) ≃L[ℝ] Z
  action : ∀ (T : Op V) x y, d.cx T (pair (x,y)) = pair (T x,T y)
  imaginary : ∀ x y, Complex.I • pair (x,y) = pair (-y,x)

/-- Ordinary real Riesz splitting along a conjugate pair and its complement.
The finite-dimensional part comes from all the other finite-multiplicity
eigenvalues. Commuting real operators preserve both Riesz summands. -/
structure SpectralBlock (T : Op V) (q : ℍ) where
  F : Submodule ℝ V
  H : Submodule ℝ V
  finF : FiniteDimensional ℝ F
  closedF : IsClosed (F : Set V)
  closedH : IsClosed (H : Set V)
  pF : V →L[ℝ] F
  pH : V →L[ℝ] H
  sum : ∀ x : V, (pF x : V) + (pH x : V) = x
  FF : ∀ x : F, pF x = x
  HH : ∀ x : H, pH x = x
  FH : ∀ x : H, pF x = 0
  HF : ∀ x : F, pH x = 0
  invF : ∀ S : Op V, (∀ x, S (T x)=T (S x)) → ∀ x∈F, S x∈F
  invH : ∀ S : Op V, (∀ x, S (T x)=T (S x)) → ∀ x∈H, S x∈H
  polyH : ∀ x ∈ H, T (T x) - (2*q.re:ℝ) • T x + x = 0

/-- Standard Riesz functional calculus and conjugation symmetry for the genuine
complexification of an operator with a finite scalar spectral decomposition:
split off all roots outside the conjugate pair. The exact hypotheses include
finite-dimensional exceptional eigenspaces, proved earlier. -/
def RealRieszLaw (d : ComparisonData V Z B) (cx : ComplexificationRealization d) : Prop :=
  ∀ T : Op V, ∀ q : ℍ, ‖q‖=1 →
    Nonempty (SpectralDecomposition (d.cx T)) →
    (∀ z ∈ spectrum ℂ (d.cx T), z ∉ ({rootPlus q,rootMinus q} : Set ℂ) →
       FiniteDimensional ℂ (d.cx T-z•(1:COp Z)).toLinearMap.ker) →
    Nonempty (SpectralBlock T q)

lemma exceptional_finite [CompleteSpace Z] (d : ComparisonData V Z B)
    (hFred : SSParametrix Z) (hBoundary : BoundaryFredholmLaw d)
    (hCircle : SpectrumCircleLaw Z) (u : G V)
    (z : ℂ) (hz : z ∈ spectrum ℂ (complexVal d u))
    (hne : z ∉ ({rootPlus (realVal d u),rootMinus (realVal d u)} : Set ℂ)) :
    FiniteDimensional ℂ (complexVal d u-z•(1:COp Z)).toLinearMap.ker := by
  have hc := hCircle (complexRep d u) ⟨1,complexRep_powers d u⟩
  have hu := quotient_off_root d hFred (isoVal referenceNorm u) (realVal_unit d u) z hne
  rw [← map_one d.pi,← map_smul,← map_sub] at hu
  exact (hBoundary _ z (spectral_boundary_of_circle _ hc hz) hu).2

lemma real_spectral_block [CompleteSpace Z] (d : ComparisonData V Z B)
    (cx : ComplexificationRealization d) (hRiesz : RealRieszLaw d cx)
    (hFred : SSParametrix Z) (hBoundary : BoundaryFredholmLaw d)
    (hFR : FRSpectralLaw Z) (hNo : NoUnconditional (𝕜:=ℂ) (V:=Z))
    (hCircle : SpectrumCircleLaw Z) (hFS : FiniteSpectrumLaw (COp Z)) (u : G V) :
    Nonempty (SpectralBlock (isoVal referenceNorm u) (realVal d u)) := by
  apply hRiesz _ _ (realVal_unit d u)
  · exact actual_complex_decomposition d hFred hBoundary hFR hNo hCircle hFS u
  · intro z hz hne
    exact exceptional_finite d hFred hBoundary hCircle u z hz hne

def commRestricted (U : Submodule ℝ V) (S : Op V) (h : ∀ x∈U, S x∈U) : Op U :=
  (S.comp U.subtypeL).codRestrict U (fun x => h x x.property)

lemma commRestricted_apply (U : Submodule ℝ V) (S : Op V) (h : ∀ x∈U, S x∈U) (x : U) :
    ((commRestricted U S h x : U):V)=S x := rfl

lemma commRestricted_mem (U : Submodule ℝ V) (g : G V)
    (h : ∀ x∈U, isoVal referenceNorm g x∈U)
    (hi : ∀ x∈U, isoVal referenceNorm g⁻¹ x∈U) :
    commRestricted U (isoVal referenceNorm g) h ∈ Isometries (referenceNorm : EqNorm U) := by
  let R := commRestricted U (isoVal referenceNorm g) h
  let S := commRestricted U (isoVal referenceNorm g⁻¹) hi
  have hl : Function.LeftInverse S R := by
    intro x; apply Subtype.ext
    change isoVal referenceNorm g⁻¹ (isoVal referenceNorm g x) = x
    rw [← iso_action_mul,inv_mul_cancel,map_one]
    rfl
  have hr : Function.RightInverse S R := by
    intro x; apply Subtype.ext
    change isoVal referenceNorm g (isoVal referenceNorm g⁻¹ x) = x
    rw [← iso_action_mul,mul_inv_cancel,map_one]
    rfl
  exact ⟨⟨hl.injective,hr.surjective⟩,fun x => isoVal_preserves referenceNorm g x⟩

def restrictedT {T : Op V} {q : ℍ} (s : SpectralBlock T q) : Op s.H :=
  commRestricted s.H T (s.invH T (fun x=>rfl))

def complexJ {T : Op V} {q : ℍ} (s : SpectralBlock T q) : Op s.H :=
  (imagLength q)⁻¹ • (restrictedT s - q.re • (1:Op s.H))

/-- The nonreal two-root Riesz summand has the genuine square-minus-identity
operator obtained by scaling T-aI. -/
lemma complexJ_involution {T : Op V} {q : ℍ} (s : SpectralBlock T q)
    (hq : ‖q‖=1) (hpos : 0 < imagLength q) :
    ∀ x : s.H, complexJ s (complexJ s x) = -x := by
  intro x
  have hp := s.polyH x x.property
  have hp' : restrictedT s (restrictedT s x) - (2*q.re:ℝ) • restrictedT s x + x = 0 := by
    apply Subtype.ext
    exact hp
  have ht := quat_unit_parts q hq
  have hscalar : (imagLength q)⁻¹ * (imagLength q)⁻¹ * (q.re^2 - 1) = -1 := by
    field_simp [hpos.ne']
    nlinarith
  have hadd :
      restrictedT s (restrictedT s x) = (2*q.re:ℝ) • restrictedT s x-x := by
    calc
      restrictedT s (restrictedT s x) =
        (restrictedT s (restrictedT s x) - (2*q.re:ℝ) • restrictedT s x + x) +
          ((2*q.re:ℝ) • restrictedT s x-x) := by abel
      _ = _ := by rw [hp',zero_add]
  calc
    complexJ s (complexJ s x) =
      ((imagLength q)⁻¹ * (imagLength q)⁻¹ * (q.re^2 - 1)) • x := by
        simp only [complexJ,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
          ContinuousLinearMap.one_apply,map_smul,map_sub,smul_sub,smul_smul]
        rw [hadd]
        module
    _ = -x := by rw [hscalar,neg_one_smul]

lemma complexJ_commutes {T : Op V} {q : ℍ} (s : SpectralBlock T q)
    (S : Op V) (hS : ∀ x, S (T x)=T (S x)) :
    ∀ x : s.H, commRestricted s.H S (s.invH S hS) (complexJ s x) =
      complexJ s (commRestricted s.H S (s.invH S hS) x) := by
  intro x
  have hh : commRestricted s.H S (s.invH S hS) (restrictedT s x) =
      restrictedT s (commRestricted s.H S (s.invH S hS) x) := by
    apply Subtype.ext
    exact hS x
  simp only [complexJ,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.one_apply,map_smul,map_sub,hh]

def blockGlue {T : Op V} {q : ℍ} (s : SpectralBlock T q) (a : Op s.F) (b : Op s.H) : Op V :=
  s.F.subtypeL.comp (a.comp s.pF) + s.H.subtypeL.comp (b.comp s.pH)

lemma blockGlue_continuous {T : Op V} {q : ℍ} (s : SpectralBlock T q) :
    Continuous (fun z : Op s.F × Op s.H => blockGlue s z.1 z.2) := by
  unfold blockGlue
  fun_prop

lemma blockGlue_restrict {T : Op V} {q : ℍ} (s : SpectralBlock T q)
    (S : Op V) (hS : ∀ x,S (T x)=T (S x)) :
    blockGlue s (commRestricted s.F S (s.invF S hS))
      (commRestricted s.H S (s.invH S hS)) = S := by
  ext x
  change S (s.pF x:V)+S (s.pH x:V)=S x
  rw [← map_add,s.sum]

theorem abelian_block_compact {T : Op V} {q : ℍ} (s : SpectralBlock T q)
    (A : Subgroup (G V)) (hClosed : IsClosed (A : Set (G V)))
    (hComm : ∀ g∈A, ∀ x : V, isoVal referenceNorm g (T x)=T (isoVal referenceNorm g x))
    (K : Set (Op s.H)) (hK : IsCompact K)
    (hKin : ∀ g : G V, ∀ hg : g∈A, commRestricted s.H (isoVal referenceNorm g) (s.invH _ (hComm g hg)) ∈ K) :
    IsCompact (A : Set (G V)) := by
  letI : FiniteDimensional ℝ s.F := s.finF
  let L : Set (Op s.F) := Metric.closedBall 0 1
  have hL : IsCompact L := isCompact_closedBall _ _
  let M := (fun z : Op s.F × Op s.H => blockGlue s z.1 z.2) '' (L ×ˢ K)
  have hc : IsCompact M := (hL.prod hK).image (blockGlue_continuous s)
  have hin : ∀ g∈A, isoVal referenceNorm g ∈ M := by
    intro g hg
    let rF := commRestricted s.F (isoVal referenceNorm g) (s.invF _ (hComm g hg))
    let rH := commRestricted s.H (isoVal referenceNorm g) (s.invH _ (hComm g hg))
    have hr : ‖rF‖≤1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro x
      rw [one_mul]
      exact le_of_eq (isoVal_preserves referenceNorm g x)
    refine ⟨(rF,rH),⟨?_,hKin g hg⟩,blockGlue_restrict s _ (hComm g hg)⟩
    simpa [L,Metric.mem_closedBall,dist_eq_norm] using hr
  have hP : IsCompact (M ×ˢ (MulOpposite.op '' M)) := hc.prod (hc.image MulOpposite.continuous_op)
  apply ((isoPair_closed_embedding referenceNorm).isCompact_preimage hP).of_isClosed_subset hClosed
  intro g hg
  exact ⟨hin g hg,⟨isoVal referenceNorm g⁻¹,hin g⁻¹ (A.inv_mem hg),rfl⟩⟩

end MaximalNorm

