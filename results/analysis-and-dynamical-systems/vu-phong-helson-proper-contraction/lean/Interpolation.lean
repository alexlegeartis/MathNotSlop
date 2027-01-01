import Weak
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.LocallyConvex.AbsConvex
open Filter Topology Set NormedSpace TopologicalSpace
open scoped Pointwise ComplexOrder
namespace Helson
noncomputable section
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
def gaugeBall (W : Set Z) (k : ℕ) : Set Z := (2:ℝ)^(k+1) • W + ((2:ℝ)^(k+1))⁻¹ • Metric.closedBall 0 1
def pen (W : Set Z) (k : ℕ) (z : Z) : ℝ := gauge (gaugeBall W k) z ^ 2
structure Interp (W : Set Z) where
  Y : Type
  [normed : NormedAddCommGroup Y]
  [module : NormedSpace ℂ Y]
  [complete : CompleteSpace Y]
  [separable : SeparableSpace Y]
  reflexive : Reflexive Y
  J : Y →L[ℂ] Z
  inj : Function.Injective J
  contains : W ⊆ Set.range J
  image : ∀ z, z ∈ Set.range J ↔ Summable (fun k => pen W k z)
  norm_eq : ∀ y, ‖y‖ = Real.sqrt (∑' k, pen W k (J y))
attribute [instance] Interp.normed Interp.module Interp.complete Interp.separable
-- DFJP Lemma 1(i),(ii),(iv),(xi), applying real gauges to a complex-balanced W.
def DFJPInput : Prop := ∀ (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
  (W : Set Z), 0 ∈ W → AbsConvex ℂ W → Bornology.IsBounded W → IsSeparable W →
  IsCompact (closure (toWeakSpace ℂ Z '' W)) → Nonempty (Interp W)
-- Krein–Smulian: weakly compact K has relatively weakly compact absolutely convex closed hull.
def KreinInput : Prop := ∀ (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
  (K : Set Z), IsCompact (toWeakSpace ℂ Z '' K) →
  IsCompact (closure (toWeakSpace ℂ Z '' (closedAbsConvexHull ℂ K)))
lemma pen_invariant {W : Set Z} (V : Z ≃ₗᵢ[ℂ] Z) (hV : ∀ z, V z ∈ W ↔ z ∈ W) (k : ℕ) (z : Z) :
    pen W k (V z) = pen W k z := by
  have hmap (r : ℝ) (x : Z) : V (r • x) = r • V x := (V.toLinearEquiv.restrictScalars ℝ).map_smul r x
  have HB (x : Z) : V x ∈ gaugeBall W k ↔ x ∈ gaugeBall W k := by
    constructor
    · intro hx
      obtain ⟨a,⟨w,hw,rfl⟩,b,⟨u,hu,rfl⟩,H⟩ := hx
      have hw' : V.symm w ∈ W := (hV _).mp (by simpa using hw)
      have hu' : V.symm u ∈ Metric.closedBall (0:Z) 1 := by
        simpa [Metric.mem_closedBall,dist_zero_right] using hu
      refine ⟨_,⟨_,hw',rfl⟩,_,⟨_,hu',rfl⟩,?_⟩
      apply V.injective
      simpa only [map_add,hmap,LinearIsometryEquiv.apply_symm_apply] using H
    · rintro ⟨a,⟨w,hw,rfl⟩,b,⟨u,hu,rfl⟩,rfl⟩
      refine ⟨_,⟨V w,(hV _).mpr hw,rfl⟩,_,⟨V u,?_,rfl⟩,?_⟩
      · simpa [Metric.mem_closedBall,dist_zero_right] using hu
      · simp only [map_add,hmap]
  unfold pen gauge
  congr 2
  ext r
  constructor
  · rintro ⟨hr,⟨v,hv,he⟩⟩
    refine ⟨hr,⟨V.symm v,(HB _).mp (by simpa using hv),?_⟩⟩
    apply V.injective
    simpa only [hmap,LinearIsometryEquiv.apply_symm_apply] using he
  · rintro ⟨hr,⟨v,hv,he⟩⟩
    exact ⟨hr,⟨V v,(HB v).mpr hv,by change r • V v=V z; rw [← hmap]; exact congrArg V he⟩⟩
variable {W : Set Z} (I : Interp W)
lemma lift_mem (V : Z ≃ₗᵢ[ℂ] Z) (hV : ∀ z, V z ∈ W ↔ z ∈ W) (y : I.Y) : V (I.J y) ∈ Set.range I.J := by
  apply (I.image _).mpr
  have h := (I.image (I.J y)).mp ⟨y,rfl⟩
  simpa only [pen_invariant V hV] using h
def liftFun (V : Z ≃ₗᵢ[ℂ] Z) (hV : ∀ z, V z ∈ W ↔ z ∈ W) (y : I.Y) : I.Y := Classical.choose (lift_mem I V hV y)
lemma liftFun_spec (V : Z ≃ₗᵢ[ℂ] Z) (hV : ∀ z, V z ∈ W ↔ z ∈ W) (y : I.Y) : I.J (liftFun I V hV y)=V (I.J y) := Classical.choose_spec (lift_mem I V hV y)
def liftIso (V : Z ≃ₗᵢ[ℂ] Z) (hV : ∀ z, V z ∈ W ↔ z ∈ W) : I.Y ≃ₗᵢ[ℂ] I.Y := by
  have hV' (z : Z) : V.symm z ∈ W ↔ z ∈ W := by simpa only [LinearIsometryEquiv.apply_symm_apply] using (hV (V.symm z)).symm
  refine {toFun:=liftFun I V hV,invFun:=liftFun I V.symm hV',left_inv:=?_,right_inv:=?_,map_add':=?_,map_smul':=?_,norm_map':=?_}
  · intro a b; apply I.inj; simp only [liftFun_spec,map_add]
  · intro a b; apply I.inj; simp only [liftFun_spec,RingHom.id_apply,map_smul]
  · intro y; apply I.inj; rw [liftFun_spec,liftFun_spec,LinearIsometryEquiv.symm_apply_apply]
  · intro y; apply I.inj; rw [liftFun_spec,liftFun_spec,LinearIsometryEquiv.apply_symm_apply]
  · intro y
    change ‖liftFun I V hV y‖=‖y‖
    rw [I.norm_eq,I.norm_eq,liftFun_spec]
    simp only [pen_invariant V hV]
@[simp] lemma liftIso_spec (V : Z ≃ₗᵢ[ℂ] Z) (hV : ∀ z, V z ∈ W ↔ z ∈ W) (y : I.Y) : I.J (liftIso I V hV y)=V (I.J y) := liftFun_spec I V hV y
end
end Helson
