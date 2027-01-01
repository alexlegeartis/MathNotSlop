import Base
namespace BMR
open Complex
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace ℂ X]
    [IsScalarTower ℝ ℂ X]

def formEquiv [CompleteSpace X] (R : Submodule ℝ X) (h : RealForm R) :
    (R × R) ≃L[ℝ] X := by
  letI : CompleteSpace R := h.closed.completeSpace_coe
  let L : (R × R) →L[ℝ] X := R.subtypeL.coprod (I • R.subtypeL)
  refine ContinuousLinearEquiv.ofBijective L ?_ (LinearMap.range_eq_top.mpr ?_)
  · apply le_antisymm _ bot_le
    intro w hw
    change (w.1 : X) + I • (w.2 : X) = 0 at hw
    have e : I • (w.2 : X) = -(w.1 : X) := by simpa only [neg_add_cancel_left, neg_add_cancel, zero_add, add_zero] using congrArg (fun t : X => -(w.1 : X) + t) hw
    have h2 := h.sep _ w.2.property (e.symm ▸ R.neg_mem w.1.property)
    have h1 : (w.1 : X) = 0 := by simpa [h2] using hw
    change w = 0
    exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
  · intro z
    obtain ⟨x,hx,y,hy,he⟩ := h.all z
    exact ⟨(⟨x,hx⟩,⟨y,hy⟩),he⟩

def imageR (T : Operator X) (R : Submodule ℝ X) :=
  R.map (T.restrictScalars ℝ).toLinearMap

lemma image_inv {C C' : Collection X} {R : Submodule ℝ X} {T : Operator X}
    (hi : Intertwines C T C') (hr : InvReal C' R) : InvReal C (imageR T R) := by
  rintro A ha _ ⟨x,hx,rfl⟩
  obtain ⟨B,hb,he⟩ := hi A ha
  exact ⟨B x,hr B hb x hx,congrArg (fun U : Operator X => U x) he.symm⟩

lemma image_sep {R : Submodule ℝ X} {T : Operator X}
    (ht : Function.Injective T) (hs : Separating R) : Separating (imageR T R) := by
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  change T y = I • T x at he
  have e : y = I • x := ht (he.trans (map_smul T I x).symm)
  change T x = 0
  rw [hs x hx (e ▸ hy),map_zero]

def imageMap (T : Operator X) (R : Submodule ℝ X) : R →L[ℝ] imageR T R :=
  ((T.restrictScalars ℝ).comp R.subtypeL).codRestrict _ (fun x => ⟨x,x.property,rfl⟩)

def imageEquiv [CompleteSpace X] (T : Operator X) (R : Submodule ℝ X)
    (ht : Function.Injective T) (hr : IsClosed (R : Set X))
    (hc : IsClosed (imageR T R : Set X)) : R ≃L[ℝ] imageR T R := by
  letI : CompleteSpace R := hr.completeSpace_coe
  letI : CompleteSpace (imageR T R) := hc.completeSpace_coe
  refine ContinuousLinearEquiv.ofBijective (imageMap T R) (LinearMap.ker_eq_bot.mpr ?_)
    (LinearMap.range_eq_top.mpr ?_)
  · intro x y he
    exact Subtype.ext (ht (congrArg (fun t : imageR T R => (t : X)) he))
  · rintro ⟨z,x,hx,he⟩
    exact ⟨⟨x,hx⟩,Subtype.ext he⟩
end
end BMR
