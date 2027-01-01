import Criterion
import DenseBasis
import CCCImage
import Index
import Split
import Mixed
import Square
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.SetTheory.Cardinal.Arithmetic

open Set Filter Topology TopologicalSpace Cardinal
open scoped BigOperators
namespace Mykh
noncomputable section
/-- Osipov, Lemma 4.1: every separately continuous real-valued
function on the product of a topological and a metrizable space is
Baire class one. This statement is independent of the bounding number. -/
def MetricInput : Prop :=
  ∀ (Z M : Type) [TopologicalSpace Z] [TopologicalSpace M] [MetrizableSpace M]
    (f : Z×M→ℝ), (∀ y, Continuous (fun x => f (x,y))) →
    (∀ x, Continuous (fun y => f (x,y))) → BaireOne f

def reindex {ι κ : Type*} (e : ι ≃ κ) : E ι ≃ₜ E κ := by
  let L : (ι→₀ℝ) ≃ₗ[ℝ] (κ→₀ℝ) := Finsupp.domLCongr e
  exact { toEquiv := L.toEquiv
          continuous_toFun := weak_map L.toLinearMap
          continuous_invFun := weak_map L.symm.toLinearMap }

def doubleIndex : Index ≃ Index⊕Index := by
  have H : #(Index⊕Index) = #Index := by
    rw [mk_sum,lift_id]
    apply add_eq_self
    simpa [Index] using (aleph0_le_aleph_one : (ℵ₀ : Cardinal.{0}) ≤ ℵ₁)
  exact (Cardinal.eq.mp H.symm).some

def squareHomeo : E Index ≃ₜ E Index×E Index :=
  (reindex doubleIndex).trans (splitHomeo Index Index)

theorem E_square (prior : WeierstrassInput Index) (metric : MetricInput)
    (f : E Index×E Index→ℝ) (h1 : ∀ y, Continuous (fun x => f (x,y)))
    (h2 : ∀ x, Continuous (fun y => f (x,y))) : BaireOne f := by
  obtain ⟨t,ht,htb⟩ := index_embed
  let H := squareHomeo
  let g : E Index→ℝ := f ∘ H
  have hl : localBaire g := by
    intro A
    let G : (A→ℝ)×(A→ℝ)→ℝ :=
      fun z => f ((H (embed A z.1)).1,(H (embed A z.2)).2)
    have hG1 (y : A→ℝ) : Continuous (fun x => G (x,y)) :=
      (h1 ((H (embed A y)).2)).comp (continuous_fst.comp (H.continuous.comp (embed_cont A)))
    have hG2 (x : A→ℝ) : Continuous (fun y => G (x,y)) :=
      (h2 ((H (embed A x)).1)).comp (continuous_snd.comp (H.continuous.comp (embed_cont A)))
    have hg := metric (A→ℝ) (A→ℝ) G hG1 hG2
    have hdiag : Continuous (fun x : A→ℝ => (x,x)) := continuous_id.prodMk continuous_id
    have Hdiag := BaireOne.comp hg hdiag
    have eq : G ∘ (fun x : A→ℝ => (x,x)) = g ∘ embed A := by
      funext x
      change f ((H (embed A x)).1,(H (embed A x)).2) = f (H (embed A x))
      rw [Prod.eta]
    rw [eq] at Hdiag
    exact Hdiag
  have hg := (criterion prior count_index t ht htb g).mpr hl
  have hB := hg.comp H.symm.continuous
  simpa only [g,Function.comp_def,Homeomorph.apply_symm_apply] using hB

abbrev Interval := Icc (-1:ℝ) 1
abbrev Cube := Index→Interval

/-- Osipov, Lemma 4.3 realized via the countable section quotient,
using only the unconditional metric-factor result. The cube's
separability is his unconditional Lemma 5.2. -/
theorem X_square (metric : MetricInput) (sepCube : SeparableSpace Cube)
    (f : Cube×Cube→ℝ) (h1 : ∀ y, Continuous (fun x => f (x,y)))
    (h2 : ∀ x, Continuous (fun y => f (x,y))) : BaireOne f := by
  letI : SeparableSpace Cube := sepCube
  letI : Nonempty Cube := ⟨fun _ => ⟨0,by norm_num⟩⟩
  exact Mixed.compact_square f h1 h2 (fun M hM F hF1 hF2 => metric Cube M F hF1 hF2)

def pair (z : Cube×E Index) : ℝ := L (fun i => (z.1 i).val) z.2
lemma pair_c1 (a : E Index) : Continuous (fun x : Cube => pair (x,a)) := by
  unfold pair
  simp_rw [L_sum]
  exact continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_subtype_val.comp (continuous_apply i)))
lemma pair_c2 (x : Cube) : Continuous (fun a : E Index => pair (x,a)) := by
  change Continuous (L (fun i => (x i).val))
  exact L_cont _
lemma pair_sep (x y : Cube) (h : ∀ a, pair (x,a)=pair (y,a)) : x=y := by
  funext i
  apply Subtype.ext
  have H := h (weak (Finsupp.single i 1))
  simpa [pair,L_single] using H

theorem cube_nonsecond : ¬ SecondCountableTopology Cube := by
  letI : Uncountable Index := unc_index
  let a : Interval := ⟨0,by norm_num⟩
  let b : Interval := ⟨1,by norm_num⟩
  exact cube_not_second a b (by intro h; have H := congrArg Subtype.val h; norm_num [a,b] at H)

theorem mixed_not_Baire (prior : ∀ κ : Type, CCC (κ→ℝ)) : ¬ BaireOne pair := by
  intro h
  obtain ⟨F,hF,h⟩ := h
  have hc : ∀ T : C(E Index,C(Cube,ℝ)), SeparableSpace (range T) := by
    intro T
    exact Mixed.separable_surj (weak_CCC prior) (rangeFactorization T)
      (T.continuous.subtype_mk _) (rangeFactorization_surjective)
  exact cube_nonsecond (Mixed.countable_pair pair pair_sep hc F hF h)

/-- The literal named ZFC counterexample in Note 2045. All inputs are
unconditional classical results: finite-dimensional Weierstrass,
Osipov's metric factor and cube separability, and arbitrary product
CCC of real lines. In particular no cardinal bounding-number premise. -/
theorem counterexample (polynomial : WeierstrassInput Index) (metric : MetricInput)
    (sepCube : SeparableSpace Cube) (cccProduct : ∀ κ : Type, CCC (κ→ℝ)) :
    CompletelyRegularSpace (E Index) ∧ T2Space (E Index) ∧
    CompletelyRegularSpace Cube ∧ T2Space Cube ∧
    (∀ f : E Index×E Index→ℝ, (∀ y, Continuous (fun x => f (x,y))) →
      (∀ x, Continuous (fun y => f (x,y))) → BaireOne f) ∧
    (∀ f : Cube×Cube→ℝ, (∀ y, Continuous (fun x => f (x,y))) →
      (∀ x, Continuous (fun y => f (x,y))) → BaireOne f) ∧
    (∀ a, Continuous (fun x : Cube => pair (x,a))) ∧
    (∀ x, Continuous (fun a : E Index => pair (x,a))) ∧ ¬ BaireOne pair :=
  ⟨inferInstance,inferInstance,inferInstance,inferInstance,E_square polynomial metric,
    X_square metric sepCube,pair_c1,pair_c2,mixed_not_Baire cccProduct⟩

end
end Mykh
