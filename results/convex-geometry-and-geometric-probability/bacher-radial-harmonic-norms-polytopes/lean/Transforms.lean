import HarmonicBasis
import SpectralAlgebra
import PatternBodies
open scoped BigOperators Real InnerProductSpace ENNReal NNReal Topology
open Set Function MeasureTheory Filter Bornology
namespace Bacher
noncomputable section

def LocallyBounded (ψ : ℝ→ℝ) : Prop := ∀R : ℝ,∃C : ℝ,∀r,|r|≤R→|ψ r|≤C

theorem globally_local {ψ : ℝ→ℝ} (h : ∃C : ℝ,∀r,|ψ r|≤C) : LocallyBounded ψ := by
  obtain ⟨C,hC⟩:=h
  exact fun _=>⟨C,fun r _=>hC r⟩

theorem id_local : LocallyBounded id := fun R=>⟨R,fun _ h=>h⟩

def transformed {m : ℕ} (A : Set (Space m)) (hA : A.Finite) (hN : ∀a∈A,‖a‖≤2)
    (hb : IsBounded (halfBody A)) (ψ : ℝ→ℝ) (hm : Measurable ψ) (hlb : LocallyBounded ψ) : BB m :=
  transformBB A hA hN hb ψ hm (by
    obtain ⟨R,hR⟩:=radial_sph_bound hA hb
    obtain ⟨C,hC⟩:=hlb R
    exact ⟨C,fun x=>hC _ (hR x)⟩)

def baseTransform (m k : ℕ) (ψ : ℝ→ℝ) (hm : Measurable ψ) (hlb : LocallyBounded ψ) : BB m :=
  transformed (baseNormals m (N (k+1))) (baseNormals_finite m _) (fun _=>baseNormals_norm)
    (base_body_compact (N_gt_two k) (N_even (k+1))).isBounded ψ hm hlb

def singleTransform (m k : ℕ) (i : Fin (N (k+1))) (ψ : ℝ→ℝ) (hm : Measurable ψ) (hlb : LocallyBounded ψ) : BB m :=
  transformed (allNormals (patternThreshold k) {i}) (allNormals_finite _ _)
    (fun _=>allNormals_norm _ _) (body_compact (N_gt_two k) (N_even _) _ _).isBounded ψ hm hlb

theorem N_pos_succ (k : ℕ) : 0<N (k+1) := (show 0<2 by decide).trans (N_gt_two k)

def patchTransform (m k : ℕ) (ψ : ℝ→ℝ) (hm : Measurable ψ) (hlb : LocallyBounded ψ) : BB m :=
  singleTransform m k ⟨0,N_pos_succ k⟩ ψ hm hlb-baseTransform m k ψ hm hlb

def patternTransform (m k : ℕ) (b : Mask (k+1)) (ψ : ℝ→ℝ) (hm : Measurable ψ) (hlb : LocallyBounded ψ) : BB m :=
  transformed (patternNormals m k b) (allNormals_finite _ _) (fun _=>allNormals_norm _ _)
    (body_compact (N_gt_two k) (N_even _) _ _).isBounded ψ hm hlb

theorem baseTransform_fixed (m k : ℕ) (ψ : ℝ→ℝ) (hm : Measurable ψ) (hlb : LocallyBounded ψ) (j : ℤ) :
    bbRotate m (N (k+1)) j (baseTransform m k ψ hm hlb)=baseTransform m k ψ hm hlb := by
  apply Subtype.ext; funext x
  rw [bbRotate_apply]
  change ψ (radial (baseNormals m (N (k+1))) (rotate m (N (k+1)) (-j) x.1))=ψ (radial (baseNormals m (N (k+1))) x.1)
  rw [base_radial_rotate (N_pos_succ k)]

theorem patchTransform_apply (m k : ℕ) (ψ : ℝ→ℝ) (hm : Measurable ψ) (hlb : LocallyBounded ψ)
    (i : Fin (N (k+1))) (x : Sph m) :
    (bbRotate m (N (k+1)) (i.val:ℤ) (patchTransform m k ψ hm hlb)).1 x=
      ψ (radial (allNormals (patternThreshold k) {i}) x.1)-ψ (radial (baseNormals m (N (k+1))) x.1) := by
  rw [bbRotate_apply]
  change ψ (radial (allNormals (patternThreshold k) {⟨0,N_pos_succ k⟩}) (rotate m (N (k+1)) (-(i.val:ℤ)) x.1))-
    ψ (radial (baseNormals m (N (k+1))) (rotate m (N (k+1)) (-(i.val:ℤ)) x.1))=_
  rw [←single_radial_rotate (N_pos_succ k) (patternThreshold k) i,base_radial_rotate (N_pos_succ k)]

def evaluateBB {m : ℕ} (x : Sph m) : BB m→ₗ[ℝ]ℝ where
  toFun := fun f=>f.1 x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem patternTransform_superposition (m k : ℕ) (b : Mask (k+1)) (ψ : ℝ→ℝ)
    (hm : Measurable ψ) (hlb : LocallyBounded ψ) :
    patternTransform m k b ψ hm hlb=
    shiftedSum (bbRotate m (N (k+1))) b (baseTransform m k ψ hm hlb) (patchTransform m k ψ hm hlb) := by
  apply Subtype.ext; funext x
  change evaluateBB x (patternTransform m k b ψ hm hlb)=evaluateBB x (shiftedSum (bbRotate m (N (k+1))) b _ _)
  rw [shiftedSum,map_add,map_sum]
  change ψ (radial (allNormals (patternThreshold k) (range (patternIndex b))) x.1)=
    ψ (radial (baseNormals m (N (k+1))) x.1)+∑p : FullWord (k+1),
      (bbRotate m (N (k+1)) ((patternIndex b p).val:ℤ) (patchTransform m k ψ hm hlb)).1 x
  simp_rw [patchTransform_apply]
  exact transform_superposition (N_gt_two k) (N_even _) (patternThreshold k) (patternIndex b)
    (patternIndex_injective b) ψ (sph_ne_zero x)

/-- Every rotation-invariant bilinear form agrees on all transforms of
the different bodies; this includes both degree projections and L² itself. -/
theorem pattern_bilinear (m k : ℕ) (B : BB m→ₗ[ℝ]BB m→ₗ[ℝ]ℝ)
    (hinv : ∀i f g,B (bbRotate m (N (k+1)) i f) (bbRotate m (N (k+1)) i g)=B f g)
    (b c : Mask (k+1)) (ψ χ : ℝ→ℝ) (hm : Measurable ψ) (hn : Measurable χ)
    (hp : LocallyBounded ψ) (hq : LocallyBounded χ) :
    B (patternTransform m k b ψ hm hp) (patternTransform m k b χ hn hq)=
    B (patternTransform m k c ψ hm hp) (patternTransform m k c χ hn hq) := by
  simp_rw [patternTransform_superposition]
  exact shiftedSum_bilinear (bbRotate m (N (k+1))) B (bbRotate_zero _ _) (bbRotate_add _ _) hinv b c
    _ _ _ _ (baseTransform_fixed m k ψ hm hp) (baseTransform_fixed m k χ hn hq)

/-- The actual cross-inner-products of each harmonic degree agree. -/
theorem pattern_harmonic_cross (m k l : ℕ) (B : HarmonicBasis m l) (H : HarmonicInvariant m l)
    (b c : Mask (k+1)) (ψ χ : ℝ→ℝ) (hm : Measurable ψ) (hn : Measurable χ)
    (hp : LocallyBounded ψ) (hq : LocallyBounded χ) :
    harmonicForm B (patternTransform m k b ψ hm hp) (patternTransform m k b χ hn hq)=
    harmonicForm B (patternTransform m k c ψ hm hp) (patternTransform m k c χ hn hq) :=
  pattern_bilinear m k (harmonicForm B) (harmonicForm_rotate B H) b c ψ χ hm hn hp hq

theorem pattern_harmonic_norm (m k l : ℕ) (B : HarmonicBasis m l) (H : HarmonicInvariant m l)
    (b c : Mask (k+1)) (ψ : ℝ→ℝ) (hm : Measurable ψ) (hp : LocallyBounded ψ) :
    harmonicNorm B (patternTransform m k b ψ hm hp)=harmonicNorm B (patternTransform m k c ψ hm hp) :=
  congrArg Real.sqrt (pattern_harmonic_cross m k l B H b c ψ ψ hm hm hp hp)

/-- Original untransformed radial data, as actual bounded Borel function. -/
def patternRadialBB (m k : ℕ) (b : Mask (k+1)) : BB m :=
  radialBB (patternNormals m k b) (allNormals_finite _ _) (fun _=>allNormals_norm _ _)
    (body_compact (N_gt_two k) (N_even _) _ _).isBounded

theorem pattern_radial_norm (m k l : ℕ) (B : HarmonicBasis m l) (H : HarmonicInvariant m l)
    (b c : Mask (k+1)) :
    harmonicNorm B (patternRadialBB m k b)=harmonicNorm B (patternRadialBB m k c) := by
  exact pattern_harmonic_norm m k l B H b c id measurable_id id_local

end
end Bacher
