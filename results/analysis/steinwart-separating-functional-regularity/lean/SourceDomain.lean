import DensityLevel
import ExtraExample

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Steinwart
noncomputable section
variable {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
variable (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- The probability-space canonical inclusion, with norm bound 1. -/
def includeLpLinear (hpq : p ≤ q) : Lp ℝ q ν →ₗ[ℝ] Lp ℝ p ν where
  toFun f := ⟨f.val, Lp.antitone hpq f.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem includeLp_norm (hpq : p ≤ q) (f : Lp ℝ q ν) :
    ‖includeLpLinear ν p q hpq f‖ ≤ ‖f‖ := by
  rw [Lp.norm_def,Lp.norm_def]
  apply ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
  exact eLpNorm_le_eLpNorm_of_exponent_le hpq (Lp.aestronglyMeasurable f)

def includeLp (hpq : p ≤ q) : Lp ℝ q ν →L[ℝ] Lp ℝ p ν :=
  (includeLpLinear ν p q hpq).mkContinuous 1 (fun f => by rw [one_mul]; exact includeLp_norm ν p q hpq f)

theorem includeLp_coe (hpq : p ≤ q) (f : Lp ℝ q ν) :
    ⇑(includeLp ν p q hpq f) = ⇑f := rfl

theorem includeLp_inj (hpq : p ≤ q) : Function.Injective (includeLp ν p q hpq) := by
  intro f g h
  apply Subtype.ext
  exact congrArg (fun z : Lp ℝ p ν => z.val) h

theorem include_density (hpq : p ≤ q) (f : Lp ℝ q ν) :
    includeLp ν p q hpq f ∈ Densities ν p ↔ f ∈ Densities ν q := by
  simp only [Densities,mem_ofPred_eq,includeLp_coe]

def massCLM : Lp ℝ p ν →L[ℝ] ℝ :=
  L1.integralCLM.comp (includeLp ν 1 p (Fact.out : 1 ≤ p))

theorem massCLM_eq (f : Lp ℝ p ν) : massCLM ν p f = mass ν p f := by
  rw [massCLM,ContinuousLinearMap.comp_apply,← L1.integral_eq,
    L1.integral_eq_integral,mass,includeLp_coe]

/-- Source B1, with the actual mass functional. -/
theorem B1 (f : Lp ℝ p ν) (hf : f ∈ Densities ν p) : massCLM ν p f = 1 := by
  rw [massCLM_eq]; exact hf.2.1

def toLinf (f : boundedSpace ν p) : Lp ℝ ∞ ν :=
  (show MemLp (f.val : α → ℝ) ∞ ν from f.property).toLp f.val

theorem toLinf_ae (f : boundedSpace ν p) : ⇑(toLinf ν p f) =ᵐ[ν] f.val :=
  MemLp.coeFn_toLp _

/-- The auxiliary norm is the pullback of L∞ under this injective linear map. -/
def linfLinear : boundedSpace ν p →ₗ[ℝ] Lp ℝ ∞ ν where
  toFun := toLinf ν p
  map_add' f g := by
    apply Lp.ext
    filter_upwards [toLinf_ae ν p (f+g),toLinf_ae ν p f,toLinf_ae ν p g,
      Lp.coeFn_add f.val g.val,Lp.coeFn_add (toLinf ν p f) (toLinf ν p g)] with x h₁ h₂ h₃ h₄ h₅
    rw [h₁,h₅,Pi.add_apply,h₂,h₃]
    exact h₄
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [toLinf_ae ν p (c • f),toLinf_ae ν p f,
      Lp.coeFn_smul c f.val,Lp.coeFn_smul c (toLinf ν p f)] with x h₁ h₂ h₃ h₄
    change (toLinf ν p (c • f)) x = (c • toLinf ν p f) x
    rw [h₁,h₄,Pi.smul_apply,h₂]
    exact h₃

theorem linf_inj : Function.Injective (linfLinear ν p) := by
  intro f g hf
  apply Subtype.ext
  apply Lp.ext
  have heq : toLinf ν p f = toLinf ν p g := hf
  filter_upwards [toLinf_ae ν p f,toLinf_ae ν p g] with x hx hy
  rw [← hx,← hy,heq]

theorem linf_dominates (f : boundedSpace ν p) : ‖f.val‖ ≤ ‖linfLinear ν p f‖ := by
  have heq : includeLp ν p ∞ le_top (toLinf ν p f) = f.val := by
    apply Lp.ext
    rw [includeLp_coe]
    exact toLinf_ae ν p f
  change ‖f.val‖ ≤ ‖toLinf ν p f‖
  rw [← heq]
  exact includeLp_norm ν p ∞ le_top (toLinf ν p f)

def Tangent : Submodule ℝ (Lp ℝ p ν) := boundedSpace ν p ⊓ (massCLM ν p).ker

/-- The source's relative unit ball at the constant density, in sup norm. -/
theorem unit_perturb (f : Lp ℝ p ν) (hf : f ∈ Tangent ν p)
    (hbound : ∀ᵐ x ∂ν, ‖f x‖ ≤ 1) :
    unitDensity ν p + f ∈ Densities ν p := by
  have hfMass : mass ν p f = 0 := by
    rw [← massCLM_eq]
    exact hf.2
  have hunit := unitDensity_mem ν p
  refine ⟨?_,?_,?_⟩
  · filter_upwards [Lp.coeFn_add (unitDensity ν p) f,unitDensity_ae ν p,hbound] with x hx hy hz
    rw [hx,Pi.add_apply,hy]
    rw [Real.norm_eq_abs] at hz
    linarith [neg_le_abs (f x)]
  · change mass ν p (unitDensity ν p + f) = 1
    rw [mass_add,show mass ν p (unitDensity ν p) = 1 from hunit.2.1,hfMass,add_zero]
  · exact (boundedSpace ν p).add_mem hunit.2.2 hf.1

theorem tangent_exact :
    Submodule.span ℝ ((fun f : Lp ℝ p ν => f-unitDensity ν p) '' Densities ν p) = Tangent ν p := by
  apply le_antisymm
  · apply Submodule.span_le.2
    rintro _ ⟨f,hf,rfl⟩
    refine ⟨(boundedSpace ν p).sub_mem hf.2.2 (unitDensity_mem ν p).2.2,?_⟩
    change massCLM ν p (f-unitDensity ν p) = 0
    rw [massCLM_eq,mass_sub,show mass ν p f = 1 from hf.2.1,
      show mass ν p (unitDensity ν p) = 1 from (unitDensity_mem ν p).2.1,sub_self]
  · intro f hf
    obtain ⟨M,hM,hbound⟩ := vector_bound ν p hf.1
    let t := (M+1)⁻¹
    have ht : 0 < t := inv_pos.mpr (by linarith)
    have htf : t • f ∈ Tangent ν p := (Tangent ν p).smul_mem _ hf
    have hnorm : ∀ᵐ x ∂ν, ‖(t • f : Lp ℝ p ν) x‖ ≤ 1 := by
      filter_upwards [Lp.coeFn_smul t f,hbound] with x hx hy
      rw [hx,Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
      have h := mul_le_mul_of_nonneg_left hy ht.le
      have ht' : t*(M+1)=1 := by dsimp [t]; field_simp
      linarith
    have hz := unit_perturb ν p _ htf hnorm
    have hzspan : (unitDensity ν p + t • f) - unitDensity ν p ∈
        Submodule.span ℝ ((fun f : Lp ℝ p ν => f-unitDensity ν p) '' Densities ν p) :=
      Submodule.subset_span ⟨_,hz,rfl⟩
    have heq : unitDensity ν p+t • f-unitDensity ν p = t • f := by abel
    rw [heq] at hzspan
    have h := Submodule.smul_mem _ t⁻¹ hzspan
    rwa [inv_smul_smul₀ ht.ne'] at h

/-- B2*: every mass-zero direction in the actual shifted span has an auxiliary
    norm through the linear embedding, dominating Lᵖ, and its unit ball is
    contained in the shifted density domain. -/
theorem B2star_ball (f : Tangent ν p)
    (hf : ‖linfLinear ν p ⟨f.val,f.property.1⟩‖ < 1) :
    unitDensity ν p + f.val ∈ Densities ν p := by
  apply unit_perturb ν p f.val f.property
  have h := Example.ae_norm_Linf (linfLinear ν p ⟨f.val,f.property.1⟩)
  filter_upwards [h,toLinf_ae ν p ⟨f.val,f.property.1⟩] with x hx hy
  change (linfLinear ν p ⟨f.val,f.property.1⟩) x = f.val x at hy
  rw [hy] at hx
  exact hx.trans hf.le

/-- The ae formulation of G2 is exactly the auxiliary L∞ bound. -/
theorem linf_bound (f : boundedSpace ν p) (e : ℝ) (he : 0 ≤ e)
    (hf : ∀ᵐ x ∂ν, ‖f.val x‖ ≤ e) : ‖linfLinear ν p f‖ ≤ e := by
  have hh : ∀ᵐ x ∂ν, ‖toLinf ν p f x‖ ≤ e := by
    filter_upwards [toLinf_ae ν p f,hf] with x hx hy
    rwa [hx]
  change ‖toLinf ν p f‖ ≤ e
  simpa using Lp.norm_le_of_ae_bound he hh

namespace Example

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : MeasurableSpace (Lp ℝ 2 μ) := borel _
local instance : BorelSpace (Lp ℝ 2 μ) := ⟨rfl⟩
local instance : MeasurableSpace E := borel _
local instance : BorelSpace E := ⟨rfl⟩

def embedL2 : Lp ℝ 2 μ →L[ℝ] E :=
  includeLp μ 1 2 (by norm_num)

/-- The counterexample satisfies the auxiliary-domain continuous and Borel
    hypotheses of the source's Corollary 3.2 in the actual L² embedding. -/
theorem auxiliary_scope (P : Pairing) :
    Function.Injective embedL2 ∧
    (embedL2 ⁻¹' B = Densities μ 2) ∧
    ContinuousOn (Gamma P ∘ embedL2) (Densities μ 2) ∧
    MeasurableSet {f ∈ Densities μ 2 | Gamma P (embedL2 f) ∈ Ioo (-1) 1} := by
  have hinj := includeLp_inj μ 1 2 (by norm_num)
  have heq : embedL2 ⁻¹' B = Densities μ 2 := by
    ext f
    exact include_density μ 1 2 (by norm_num) f
  refine ⟨hinj,heq,?_,?_⟩
  · rw [← heq]
    exact (Gamma_cont P).comp embedL2.continuous.continuousOn (fun x hx => hx)
  · have hh := (G4 P).preimage embedL2.continuous.measurable
    convert hh using 1
    ext f
    have hmem : embedL2 f ∈ B ↔ f ∈ Densities μ 2 := include_density μ 1 2 (by norm_num) f
    simp only [mem_setOf_eq,mem_preimage,hmem]

end Example

end
end Steinwart
