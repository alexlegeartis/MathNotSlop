import Incidence
import SharpResult
import Embed
import Param
import Isotopy
namespace Greenspan
def NoThree (b : ℝ) : Prop :=
  ∀ z : Fin 3 → U, Function.Injective z → ¬ Collinear ℝ (Set.range (curve b ∘ z))
def NoFour (b : ℝ) : Prop :=
  ∀ z : Fin 4 → U, Function.Injective z → ¬ Concyclic (curve b ∘ z)
theorem no_three_iff {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    NoThree b ↔ b ≤ 1/3 := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨z,hi,hz,hc⟩ := sharp_three (not_le.mp hn) hb1
    let u : Fin 3 → U := fun i => ⟨z i,hz i⟩
    have hu : Function.Injective u := fun i j he => hi (congrArg Subtype.val he)
    exact h u hu hc
  · intro hh z hi
    exact no_three hb hh (fun i => (z i).val) (fun i => (z i).property)
      (fun i j he => hi (Subtype.ext he))
theorem no_four_all {b : ℝ} (hb : 0 < b) (hb1 : b < 1) : NoFour b := by
  intro z hi
  exact no_four hb hb1 (fun i => (z i).val) (fun i => (z i).property)
    (fun i j he => hi (Subtype.ext he))
def NoThreeImage (b : ℝ) : Prop :=
  ∀ p : Fin 3 → Pt, (∀ i, p i ∈ Set.range (curve b)) → Function.Injective p →
    ¬ Collinear ℝ (Set.range p)
def NoFourImage (b : ℝ) : Prop :=
  ∀ p : Fin 4 → Pt, (∀ i, p i ∈ Set.range (curve b)) → Function.Injective p →
    ¬ Concyclic p
lemma image_three_iff {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    NoThreeImage b ↔ NoThree b := by
  constructor
  · intro h z hz
    exact h (curve b ∘ z) (fun i => ⟨z i,rfl⟩) ((G_inj hb hb1).comp hz)
  · intro h p hp hi
    choose z hz using hp
    have H : Function.Injective z := by
      intro i j hh
      apply hi
      rw [← hz i,← hz j,hh]
    have he : curve b ∘ z=p := funext hz
    rw [← he]
    exact h z H
lemma image_four_iff {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    NoFourImage b ↔ NoFour b := by
  constructor
  · intro h z hz
    exact h (curve b ∘ z) (fun i => ⟨z i,rfl⟩) ((G_inj hb hb1).comp hz)
  · intro h p hp hi
    choose z hz using hp
    have H : Function.Injective z := by
      intro i j hh
      apply hi
      rw [← hz i,← hz j,hh]
    have he : curve b ∘ z=p := funext hz
    rw [← he]
    exact h z H
lemma displayed_formula (b t : ℝ) :
    param b t = (a b*Real.cos t/(1-b*Real.cos (2*t)),
      a b*Real.sin t/(1-b*Real.cos (2*t)),
      b*Real.sin (2*t)/(1-b*Real.cos (2*t))) := by
  simp only [param,rpar,hpar,div_mul_eq_mul_div]
/-- The entire family in the historical question. Exact Cartesian parametrization and
    an ambient isotopy to the standard circle, with both incidence conditions. -/
theorem greenspan_family {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    Topology.IsEmbedding (curve b) ∧ Unknotted (curve b) ∧
    Function.Surjective zunit ∧
    (∀ t s, zunit t=zunit s ↔ ∃ n : ℤ, t=s+(n:ℝ)*(2*Real.pi)) ∧
    (∀ t, cart (curve b (zunit t)) = param b t ∧
      AnalyticAt ℝ (param b) t ∧ deriv (param b) t ≠ 0) ∧
    NoFourImage b ∧ (NoThreeImage b ↔ b ≤ 1/3) := by
  exact ⟨curve_embedding hb hb1,unknotted hb hb1,zunit_surj,zunit_period,
    fun t => ⟨param_exact b t,param_analytic hb hb1 t,param_regular hb hb1 t⟩,
    (image_four_iff hb hb1).2 (no_four_all hb hb1),(image_three_iff hb hb1).trans (no_three_iff hb hb1)⟩
theorem greenspan_counterexample :
    Topology.IsEmbedding (curve (1/4)) ∧ Unknotted (curve (1/4)) ∧
    NoFourImage (1/4) ∧ NoThreeImage (1/4) := by
  have h := greenspan_family (b:=1/4) (by norm_num) (by norm_num)
  exact ⟨h.1,h.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.mpr (by norm_num)⟩
end Greenspan
#print axioms Greenspan.greenspan_family
#print axioms Greenspan.greenspan_counterexample
#print axioms Greenspan.no_three_iff
#print axioms Greenspan.no_four_all
#print axioms Greenspan.image_three_iff
#print axioms Greenspan.image_four_iff
#print axioms Greenspan.displayed_formula
