import RankFamily
import FormEquiv
import Obstruction
namespace BMR
open Complex
noncomputable section
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace ℂ X]
    [IsScalarTower ℝ ℂ X] [CompleteSpace X] [Nontrivial X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma form_weak {R : Submodule ℝ X} (h : RealForm R) : WeakRealForm R :=
  ⟨h.closed,h.sep,fun x => subset_closure (h.all x)⟩

def rigidIso {R R' : Submodule ℝ X} (hR : WeakRealForm R) (h' : RealForm R')
    (T : Operator X) (ht : Function.Injective T) {c : ℂ} (hc : c≠0)
    (he : ∀ x, x∈imageR T R' ↔ c⁻¹ • x∈R) : R' ≃L[ℝ] R := by
  letI : CompleteSpace R := hR.closed.completeSpace_coe
  letI : CompleteSpace R' := h'.closed.completeSpace_coe
  let L : R' →L[ℝ] X := ((c⁻¹ • T).restrictScalars ℝ).comp R'.subtypeL
  have hL (x : R') : L x ∈ R := (he (T x)).mp ⟨x,x.property,rfl⟩
  let A := L.codRestrict R hL
  refine ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr ?_)
    (LinearMap.range_eq_top.mpr ?_)
  · intro x y heq
    have H := congrArg (fun z : R => (z:X)) heq
    change c⁻¹ • T x = c⁻¹ • T y at H
    apply Subtype.ext
    apply ht
    have H' := congrArg (fun z : X => c • z) H
    simpa [smul_smul,hc] using H'
  · intro r
    have hmem : c • (r:X) ∈ imageR T R' :=
      (he (c • (r:X))).mpr (by simpa [smul_smul,hc] using r.property)
    obtain ⟨x,hx,heq⟩ := hmem
    refine ⟨⟨x,hx⟩,Subtype.ext ?_⟩
    change c⁻¹ • T x = r
    change T x = c • (r:X) at heq
    rw [heq,smul_smul,inv_mul_cancel₀ hc,one_smul]

lemma no_invariant_form {R R' : Submodule ℝ X} (hR : WeakRealForm R) (h' : RealForm R')
    (isoR : R ≃L[ℝ] E) (pair : (E×E) ≃L[ℝ] E) (hNo : ¬Nonempty (X ≃L[ℝ] E))
    (T : Operator X) (ht : Function.Injective T) :
    ¬ InvReal (rankFamily R) (imageR T R') := by
  intro hi
  obtain ⟨x,hx,hxn⟩ := weak_nonzero (form_weak h')
  have hnon : ∃ y∈imageR T R', y≠0 :=
    ⟨T x,⟨x,hx,rfl⟩,fun h => hxn (ht (by simpa using h))⟩
  obtain ⟨c,hc,he⟩ := rankFamily_rigid hR hi (image_sep ht h'.sep) hnon
  let e := (rigidIso hR h' T ht hc he).trans isoR
  apply hNo
  exact ⟨(formEquiv R' h').symm.trans ((e.prodCongr e).trans pair)⟩

lemma no_intertwiner {R : Submodule ℝ X} (hR : WeakRealForm R)
    (isoR : R ≃L[ℝ] E) (pair : (E×E) ≃L[ℝ] E) (hNo : ¬Nonempty (X ≃L[ℝ] E))
    (T : Operator X) (ht : Function.Injective T) (C' : Collection X)
    (hr : IsRealCollection C') : ¬Intertwines (rankFamily R) T C' := by
  intro hi
  obtain ⟨R',h',hinv⟩ := hr
  exact no_invariant_form hR h' isoR pair hNo T ht (image_inv hi hinv)
end
end BMR
