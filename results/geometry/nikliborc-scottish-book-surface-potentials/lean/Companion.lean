import Base
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

open Set Metric MeasureTheory Real
open scoped ENNReal
noncomputable section
namespace NP
theorem reflection_sub (x y : V) : reflect (x-y) = reflect x - reflect y := by
  apply ext3 <;> simp [reflect] <;> ring
def refIso : V ≃ᵢ V :=
  { toEquiv := ⟨reflect,reflect,reflect_reflect,reflect_reflect⟩
    isometry_toFun := Isometry.of_dist_eq (fun x y => by
      rw [dist_eq_norm,dist_eq_norm,←reflection_sub,norm_reflect]) }
@[simp] theorem refIso_apply (x : V) : refIso x = reflect x := rfl
theorem reflect_mem_iff {S : Set V} (hs : reflect '' S = S) (x : V) :
    reflect x ∈ S ↔ x ∈ S := by
  constructor
  · intro hx
    have hh : reflect (reflect x) ∈ reflect '' S := ⟨reflect x,hx,rfl⟩
    simpa [hs] using hh
  · intro hx
    rw [← hs]
    exact ⟨x,hx,rfl⟩

theorem area_reflect {K : Set V} (hs : reflect '' frontier K = frontier K) :
    Measure.map refIso (area K) = area K := by
  ext1 A hA
  rw [Measure.map_apply refIso.isometry.continuous.measurable hA]
  unfold area
  rw [Measure.smul_apply,Measure.smul_apply,
      Measure.restrict_apply (refIso.isometry.continuous.measurable hA),
      Measure.restrict_apply hA]
  have hpre : refIso ⁻¹' (A ∩ frontier K) = refIso ⁻¹' A ∩ frontier K := by
    ext x
    change (reflect x ∈ A ∧ reflect x ∈ frontier K) ↔
      (reflect x ∈ A ∧ x ∈ frontier K)
    rw [reflect_mem_iff hs]
  rw [← hpre,refIso.hausdorffMeasure_preimage]

theorem potential_reflect {K : Set V} (hs : reflect '' frontier K = frontier K)
    (f : V → ℝ) (y : V) :
    potential K f (reflect y) = potential K (f ∘ reflect) y := by
  let g : V → ℝ := fun x => f x * (dist (reflect y) x)⁻¹
  have hh := refIso.toHomeomorph.measurableEmbedding.integral_map (μ := area K) g
  change (∫ x, g x ∂Measure.map refIso (area K)) =
    ∫ x, g (refIso x) ∂area K at hh
  rw [area_reflect hs] at hh
  simpa [g,potential,Function.comp_def,← refIso_apply,
    refIso.isometry.dist_eq] using hh

/-- Classical injectivity of single-layer densities from the far exterior
  on a fixed smooth convex body, by harmonic unique continuation, layer
  continuity, Dirichlet uniqueness and the jump of its normal derivative.
  See Salsa (2008), Theorem 3.18, equations (3.94)-(3.95). -/
def LayerExteriorInjective : Prop :=
  ∀ (K : Set V) (f g : V → ℝ), GoodBody K →
  ContinuousOn f (frontier K) → ContinuousOn g (frontier K) →
    (∃ r > 0, ∀ y : V, r < ‖y‖ → potential K f y = potential K g y) →
    EqOn f g (frontier K)

theorem conditional_density_symmetry (li : LayerExteriorInjective) {K : Set V}
    (hK : GoodBody K) (hs : reflect '' frontier K = frontier K)
    {f : V → ℝ} (hf : ContinuousOn f (frontier K))
    (hpot : ∃ r > 0, ∀ y : V, r < ‖y‖ →
      potential K f (reflect y) = potential K f y) :
    ∀ x ∈ frontier K, f (reflect x) = f x := by
  have hC : Continuous reflect := refIso.isometry.continuous
  have hm : MapsTo reflect (frontier K) (frontier K) :=
    fun x hx => (reflect_mem_iff hs x).2 hx
  have hfc := hf.comp hC.continuousOn hm
  obtain ⟨r,hr,hpot⟩ := hpot
  have hcalc : EqOn f (f ∘ reflect) (frontier K) := li K f _ hK hf hfc
    ⟨r,hr,fun y hy => (hpot y hy).symm.trans (potential_reflect hs f y)⟩
  intro x hx
  exact (hcalc hx).symm

/-- A common supporting hyperplane at the contact point is automatic for
  nested full-dimensional smooth convex bodies. At a regular boundary point
  every supporting hyperplane is its tangent plane. -/
theorem common_support {K L : Set V} (hL : GoodBody L) (hsub : K ⊆ L)
    (h0 : (0 : V) ∈ frontier L) :
    ∃ ℓ : V →L[ℝ] ℝ, ℓ ≠ 0 ∧ (∀ x ∈ L, ℓ x ≤ 0) ∧ (∀ x ∈ K, ℓ x ≤ 0) := by
  obtain ⟨ℓ,hn,hh⟩ := geometric_hahn_banach_of_nonempty_interior_point
    hL.2.2.1.convex h0.2 hL.2.1
  refine ⟨ℓ,hn,?_,?_⟩
  · intro x hx; simpa using hh x hx
  · intro x hx; simpa using hh x (hsub hx)
end NP
