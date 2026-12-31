import WeakCompact
import Hilbert
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Topology.Compactness.Compact
open Set Filter Function Submodule Metric Bornology TopologicalSpace
open scoped Pointwise Topology
namespace Fonf
noncomputable section

-- Direct Banach–Alaoglu argument on the real Hilbert space, using the
-- product of compact intervals and the actual Riesz representation.
-- This discharges the sole standard external theorem used in Original.
def boundedDualFunctions (R : ℝ) : Set (H2→ℝ) :=
  {u | (∀ x y : H2,u (x+y)=u x+u y) ∧
       (∀ (a : ℝ) (x : H2),u (a•x)=a*u x) ∧
       (∀ x : H2,|u x|≤R*‖x‖)}

theorem boundedDualFunctions_closed (R : ℝ) : IsClosed (boundedDualFunctions R) := by
  let A : Set (H2→ℝ) := ⋂ x : H2,⋂ y : H2,{u | u (x+y)=u x+u y}
  let B : Set (H2→ℝ) := ⋂ a : ℝ,⋂ x : H2,{u | u (a•x)=a*u x}
  let C : Set (H2→ℝ) := ⋂ x : H2,{u | |u x|≤R*‖x‖}
  have hA : IsClosed A :=
    isClosed_iInter fun x=>isClosed_iInter fun y=>isClosed_eq (continuous_apply _)
      ((show Continuous (fun u : H2→ℝ=>u x) from continuous_apply x).add
        (show Continuous (fun u : H2→ℝ=>u y) from continuous_apply y))
  have hB : IsClosed B :=
    isClosed_iInter fun a=>isClosed_iInter fun x=>isClosed_eq (continuous_apply _)
      (continuous_const.mul (continuous_apply _))
  have hC : IsClosed C :=
    isClosed_iInter fun x=>isClosed_le (continuous_apply _).abs continuous_const
  have he : boundedDualFunctions R=A∩B∩C := by
    ext u; simp [boundedDualFunctions,A,B,C,and_assoc]
  rw [he]
  exact (hA.inter hB).inter hC

theorem boundedDualFunctions_compact (R : ℝ) : IsCompact (boundedDualFunctions R) := by
  apply (isCompact_univ_pi (s:=fun x : H2=>Icc (-R*‖x‖) (R*‖x‖)) (fun _=>isCompact_Icc)).of_isClosed_subset
    (boundedDualFunctions_closed R)
  intro u hu
  intro x _
  have hx := hu.2.2 x
  exact ⟨by linarith [(abs_le.mp hx).1],(abs_le.mp hx).2⟩

def dualMap (R : ℝ) (u : boundedDualFunctions R) : H2→ₗ[ℝ]ℝ where
  toFun := u.val
  map_add' := u.property.1
  map_smul' := u.property.2.1

def boundedDualMap (R : ℝ) (u : boundedDualFunctions R) : H2→L[ℝ]ℝ :=
  (dualMap R u).mkContinuous R (fun x=>by simpa [dualMap,Real.norm_eq_abs] using u.property.2.2 x)

@[simp] theorem boundedDualMap_apply (R : ℝ) (u : boundedDualFunctions R) (x : H2) :
    boundedDualMap R u x=u.val x := rfl
theorem boundedDualMap_norm (R : ℝ) (hR : 0≤R) (u : boundedDualFunctions R) : ‖boundedDualMap R u‖≤R :=
  (dualMap R u).mkContinuous_norm_le hR (fun x=>by simpa [dualMap,Real.norm_eq_abs] using u.property.2.2 x)

def representingVector (R : ℝ) (u : boundedDualFunctions R) : H2 :=
  (InnerProductSpace.toDual ℝ H2).symm (boundedDualMap R u)

theorem representingVector_norm (R : ℝ) (hR : 0≤R) (u : boundedDualFunctions R) :
    ‖representingVector R u‖≤R := by
  unfold representingVector
  rw [LinearIsometryEquiv.norm_map]
  exact boundedDualMap_norm R hR u

theorem representingVector_inner (R : ℝ) (u : boundedDualFunctions R) (y : H2) :
    inner ℝ (representingVector R u) y=u.val y := by
  unfold representingVector
  rw [InnerProductSpace.toDual_symm_apply,boundedDualMap_apply]

theorem representingVector_continuous_weak (R : ℝ) :
    Continuous (fun u : boundedDualFunctions R=>toWeakSpace ℝ H2 (representingVector R u)) := by
  apply WeakBilin.continuous_of_continuous_eval (topDualPairing ℝ H2).flip
  intro g
  let y := (InnerProductSpace.toDual ℝ H2).symm g
  have h : (fun u : boundedDualFunctions R=>
      (topDualPairing ℝ H2).flip (toWeakSpace ℝ H2 (representingVector R u)) g) =
      fun u=>u.val y := by
    funext u
    change g (representingVector R u)=u.val y
    rw [←InnerProductSpace.toDual_symm_apply (y:=g),real_inner_comm]
    exact representingVector_inner R u y
  rw [h]
  exact (continuous_apply y).comp continuous_subtype_val

theorem weak_closedBall_compact (R : ℝ) (hR : 0≤R) :
    IsCompact ((toWeakSpace ℝ H2) '' closedBall (0:H2) R) := by
  letI : CompactSpace (boundedDualFunctions R) := isCompact_iff_compactSpace.mp (boundedDualFunctions_compact R)
  let F (u : boundedDualFunctions R) := toWeakSpace ℝ H2 (representingVector R u)
  have he : Set.range F=(toWeakSpace ℝ H2) '' closedBall (0:H2) R := by
    ext x; constructor
    · rintro ⟨u,rfl⟩
      exact ⟨representingVector R u,by simpa [Metric.mem_closedBall,dist_eq_norm] using representingVector_norm R hR u,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      have hy' : ‖y‖≤R := by simpa [Metric.mem_closedBall,dist_eq_norm] using hy
      let g := InnerProductSpace.toDual ℝ H2 y
      let u : boundedDualFunctions R := ⟨g,by
        refine ⟨fun x z=>map_add g x z,fun a x=>by simp,?_⟩
        intro x
        rw [←Real.norm_eq_abs]
        exact ((g.le_opNorm x).trans (mul_le_mul_of_nonneg_right (by simpa [g] using hy') (norm_nonneg _)))⟩
      have hg : boundedDualMap R u=g := by ext v; rfl
      have hyrep : representingVector R u=y := by
        unfold representingVector
        rw [hg]
        exact (InnerProductSpace.toDual ℝ H2).symm_apply_apply _
      exact ⟨u,by simp [F,hyrep]⟩
  rw [←he]
  exact isCompact_range (representingVector_continuous_weak R)

-- Hahn–Banach yields weak closedness of each norm-closed convex set,
-- independently of boundedness.
theorem weak_image_closed_of_closed_convex {C : Set H2}
    (hc : IsClosed C) (hv : Convex ℝ C) : IsClosed ((toWeakSpace ℝ H2) '' C) := by
  rw [←isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  let z := (toWeakSpace ℝ H2).symm x
  have hz : z∉C := fun h=>hx ⟨z,h,(toWeakSpace ℝ H2).apply_symm_apply x⟩
  obtain ⟨g,a,hbelow,habove⟩:=geometric_hahn_banach_closed_point hv hc hz
  let U : Set (WeakSpace ℝ H2) := {u | a<g ((toWeakSpace ℝ H2).symm u)}
  have ho : IsOpen U := isOpen_lt continuous_const (weak_functional_continuous g)
  have hxU : x∈U := habove
  have hsub : U⊆((toWeakSpace ℝ H2) '' C)ᶜ := by
    intro u hu h
    obtain ⟨w,hw,rfl⟩:=h
    have hh := hbelow w hw
    have hgt : a<g w := by simpa [U] using hu
    exact (not_lt_of_ge hh.le) hgt
  exact Filter.mem_of_superset (ho.mem_nhds hxU) hsub

theorem H2_weak_compactness : WeakCompactnessInput H2 := by
  intro C hc hb hv
  obtain ⟨R,hR0,hsub⟩:=hb.subset_closedBall_lt 0 (0:H2)
  exact (weak_closedBall_compact R hR0.le).of_isClosed_subset
    (weak_image_closed_of_closed_convex hc hv) (image_mono hsub)

#print axioms weak_closedBall_compact
#print axioms weak_image_closed_of_closed_convex
#print axioms H2_weak_compactness
end
end Fonf
