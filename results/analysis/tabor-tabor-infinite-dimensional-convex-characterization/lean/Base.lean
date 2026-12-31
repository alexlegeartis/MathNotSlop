import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
open Set Function
open scoped Topology
namespace Tabor
noncomputable section

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Convexity on the literal subtype of an actual convex domain. -/
def ConvFun {K : Set X} (f : C(K,ℝ)) : Prop :=
  ∀ (x y : K) (t : ℝ),0≤t→t≤1→∀ z : K,
    z.val=(1-t)•x.val+t•y.val→f z≤(1-t)*f x+t*f y

/-- An affine map between convex domains preserves all parametrized segments. -/
def SegAffine {K : Set X} {W : Set E} (a : C(K,W)) : Prop :=
  ∀ (x y : K) (t : ℝ),0≤t→t≤1→∀ z : K,
    z.val=(1-t)•x.val+t•y.val→(a z).val=(1-t)•(a x).val+t•(a y).val

def affineRestriction {K : Set X} {W : Set E} (L : X→L[ℝ] E) (v : E)
    (m : MapsTo (fun x=>v+L x) K W) : C(K,W) :=
  ⟨fun x=>⟨v+L x.val,m x.property⟩,
    ((continuous_const.add (L.continuous.comp continuous_subtype_val))).subtype_mk _⟩

theorem affineRestriction_affine {K : Set X} {W : Set E} (L : X→L[ℝ] E) (v : E)
    (m : MapsTo (fun x=>v+L x) K W) : SegAffine (affineRestriction L v m) := by
  intro x y t ht ht1 z hz
  change v+L z.val=(1-t)•(v+L x.val)+t•(v+L y.val)
  rw [hz,map_add,map_smul,map_smul]
  module

theorem affineRestriction_lip {K : Set X} {W : Set E} (L : X→L[ℝ] E) (v : E)
    (m : MapsTo (fun x=>v+L x) K W) (x y : K) :
    dist (affineRestriction L v m x) (affineRestriction L v m y)≤‖L‖*dist x y := by
  change dist (v+L x.val) (v+L y.val)≤‖L‖*dist x.val y.val
  rw [dist_add_left]
  exact L.dist_le_opNorm _ _

theorem convex_comp {K : Set X} {W : Set E} {a : C(K,W)} (ha : SegAffine a)
    {f : C(W,ℝ)} (hf : ConvFun f) : ConvFun (f.comp a) := by
  intro x y t ht ht1 z hz
  exact hf (a x) (a y) t ht ht1 (a z) (ha x y t ht ht1 z hz)

theorem convex_const {K : Set X} (c : ℝ) : ConvFun (ContinuousMap.const K c) := by
  intro x y t ht ht1 z hz
  simp
  ring_nf
  rfl

theorem convex_zero (K : Set X) : ConvFun (0:C(K,ℝ)) := by
  exact convex_const 0

theorem convex_add {K : Set X} {f g : C(K,ℝ)} (hf : ConvFun f) (hg : ConvFun g) :
    ConvFun (f+g) := by
  intro x y t ht ht1 z hz
  change f z+g z≤(1-t)*(f x+g x)+t*(f y+g y)
  linarith [hf x y t ht ht1 z hz,hg x y t ht ht1 z hz]

theorem convex_smul {K : Set X} {f : C(K,ℝ)} (hf : ConvFun f) {c : ℝ} (hc : 0≤c) :
    ConvFun (c•f) := by
  intro x y t ht ht1 z hz
  change c*f z≤(1-t)*(c*f x)+t*(c*f y)
  have H := mul_le_mul_of_nonneg_left (hf x y t ht ht1 z hz) hc
  linarith

/-- Closed convex positively homogeneous nonempty wedge. Its zero, addition
and nonnegative scalar properties are equivalent to this definition. -/
structure ClosedCone {Z : Type*} [TopologicalSpace Z] (F : Set C(Z,ℝ)) : Prop where
  closed : IsClosed F
  zero_mem : (0:C(Z,ℝ))∈F
  add_mem : ∀ {f g},f∈F→g∈F→f+g∈F
  smul_mem : ∀ {c : ℝ} {f},0≤c→f∈F→c•f∈F

theorem cone_convex {Z : Type*} [TopologicalSpace Z] {F : Set C(Z,ℝ)} (hF : ClosedCone F) :
    Convex ℝ F := by
  intro f hf g hg a b ha hb hab
  exact hF.add_mem (hF.smul_mem ha hf) (hF.smul_mem hb hg)

theorem cone_of_convex_pos {Z : Type*} [TopologicalSpace Z] {F : Set C(Z,ℝ)}
    (hc : IsClosed F) (hv : Convex ℝ F) (h0 : (0:C(Z,ℝ))∈F)
    (hs : ∀ {r : ℝ} {f : C(Z,ℝ)}, 0 < r → f ∈ F → r • f ∈ F) : ClosedCone F := by
  refine ⟨hc,h0,?_,?_⟩
  · intro f g hf hg
    have H := hv hf hg (by norm_num : (0:ℝ)≤1/2) (by norm_num : (0:ℝ)≤1/2)
      (by norm_num : (1/2:ℝ)+1/2=1)
    have J := hs (by norm_num : (0:ℝ)<2) H
    rwa [show (2:ℝ)•((1/2:ℝ)•f+(1/2:ℝ)•g)=f+g by module] at J
  · intro c f hc' hf
    rcases hc'.eq_or_lt with he|hl
    · rw [←he,zero_smul]; exact h0
    · exact hs hl hf

theorem cone_precomp {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y]
    {F : Set C(Z,ℝ)} (hF : ClosedCone F) (p : C(Z,Y)) :
    ClosedCone {g : C(Y,ℝ) | g.comp p∈F} := by
  refine ⟨hF.closed.preimage (ContinuousMap.continuous_precomp p),hF.zero_mem,?_,?_⟩
  · intro f g hf hg
    exact hF.add_mem hf hg
  · intro c f hc hf
    exact hF.smul_mem hc hf

/-- A genuine global affine map with linear part of dimension exactly one,
operator norm strictly below ε, whose restricted composition is f. -/
def RankOneTest {K : Set X} {W : Set E} (h : C(W,ℝ)) (ε : ℝ) (f : C(K,ℝ)) : Prop :=
  ∃ (L : X→L[ℝ] E), Module.finrank ℝ (LinearMap.range L.toLinearMap)=1 ∧ ‖L‖<ε ∧
    ∃ (v : E) (m : MapsTo (fun x=>v+L x) K W), f=h.comp (affineRestriction L v m)

theorem rankOne_of_smulRight (l : X→L[ℝ]ℝ) (hl : l≠0) (w : E) (hw : w≠0) :
    Module.finrank ℝ (LinearMap.range (l.smulRight w).toLinearMap)=1 := by
  rw [ContinuousLinearMap.range_smulRight_apply hl w]
  exact finrank_span_singleton hw

theorem norm_smulRight_le (l : X→L[ℝ]ℝ) (w : E) : ‖l.smulRight w‖≤‖l‖*‖w‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro x
  change ‖l x • w‖≤(‖l‖*‖w‖)*‖x‖
  rw [norm_smul]
  calc
    _ ≤ (‖l‖*‖x‖)*‖w‖ := mul_le_mul_of_nonneg_right (l.le_opNorm x) (norm_nonneg _)
    _ = _ := by ring

end
end Tabor
