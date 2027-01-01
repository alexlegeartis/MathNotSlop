import GaloisData

namespace Erd980

open Finset
open scoped BigOperators

variable {j d : ℕ} (F : IntermediateField ℚ ℂ) (r : Fin j → ℚ)

/-- The actual set of lifts of the specified base automorphism. -/
abbrev Lifts (d : ℕ) (τ : F ≃ₐ[ℚ] F) := {σ : radField F d r ≃ₐ[ℚ] radField F d r // IsLift F d r τ σ}

lemma root_pow_add {L : Type*} [Field L] [NeZero d] {ζ : L} (hζ : IsPrimitiveRoot ζ d)
    (a b : ZMod d) : ζ^((a+b).val) = ζ^a.val * ζ^b.val := by
  rw [← pow_add, ZMod.val_add]
  exact hζ.eq_orderOf.symm ▸ pow_mod_orderOf ζ (a.val+b.val)

lemma actsBy_comp [NeZero d] {ζ : F} (hζ : IsPrimitiveRoot ζ d)
    {σ γ : radField F d r ≃ₐ[ℚ] radField F d r} {t u : Fin j → ZMod d}
    (hfix : σ (baseIncl F d r ζ)=baseIncl F d r ζ)
    (ht : ActsBy F d r ζ σ t) (hu : ActsBy F d r ζ γ u) :
    ActsBy F d r ζ (γ.trans σ) (u+t) := by
  intro i
  rw [AlgEquiv.trans_apply, hu i, map_mul, map_pow, hfix, ht i, ← mul_assoc]
  change _ = (baseIncl F d r ζ)^((u i + t i).val)*_
  have hz : IsPrimitiveRoot (baseIncl F d r ζ) d := hζ.map_of_injective (baseIncl F d r).injective
  rw [root_pow_add hz]

lemma comp_lift_of_fix (d : ℕ) {τ : F ≃ₐ[ℚ] F} {σ γ : radField F d r ≃ₐ[ℚ] radField F d r}
    (hσ : IsLift F d r τ σ) (hγ : FixBase F d r γ) : IsLift F d r τ (γ.trans σ) := by
  intro x
  rw [AlgEquiv.trans_apply, hγ x, hσ x]

lemma diff_fixes (d : ℕ) {τ : F ≃ₐ[ℚ] F} {σ σ0 : radField F d r ≃ₐ[ℚ] radField F d r}
    (hσ : IsLift F d r τ σ) (hσ0 : IsLift F d r τ σ0) : FixBase F d r (σ.trans σ0.symm) := by
  intro x
  rw [AlgEquiv.trans_apply, hσ x, ← hσ0 x, AlgEquiv.symm_apply_apply]

abbrev GeneralAnn (d : ℕ) (t : Fin j → ZMod d) : Prop :=
  ∀ u : Fin j → ZMod d, generalRelation F d r u → dot u t = 0

/-- The affine lift vector description is derived from ordinary Kummer duality on
relative automorphisms, with the shift obtained from a genuine lift. -/
theorem lift_vector_iff (hK : KummerDualityPrior) [NeZero d] (hr : ∀ i,0<r i) {ζ : F}
    (hζ : IsPrimitiveRoot ζ d) (τ : F ≃ₐ[ℚ] F) (hτζ : τ ζ = ζ)
    {σ0 : radField F d r ≃ₐ[ℚ] radField F d r} (hσ0 : IsLift F d r τ σ0)
    {t0 : Fin j → ZMod d} (ht0 : ActsBy F d r ζ σ0 t0) (t : Fin j → ZMod d) :
    (∃ σ : radField F d r ≃ₐ[ℚ] radField F d r, IsLift F d r τ σ ∧ ActsBy F d r ζ σ t) ↔
    GeneralAnn F r d (t-t0) := by
  have hfix : σ0 (baseIncl F d r ζ)=baseIncl F d r ζ := by rw [hσ0,hτζ]
  constructor
  · rintro ⟨σ,hσ,ht⟩
    let γ := σ.trans σ0.symm
    have hγ : FixBase F d r γ := diff_fixes F r d hσ hσ0
    obtain ⟨u,hu⟩ := actsBy_exists F r hr hζ γ
    have hcomp := actsBy_comp F r hζ hfix ht0 hu
    have he : γ.trans σ0 = σ := by ext x; simp [γ]
    rw [he] at hcomp
    have htu := actsBy_unique F r hr hζ ht hcomp
    have hu' : u = t-t0 := by rw [htu,add_sub_cancel_right]
    exact (hK F d j (NeZero.pos d) r hr ζ hζ (t-t0)).mp ⟨γ,hγ,hu' ▸ hu⟩
  · intro h
    obtain ⟨γ,hγ,hu⟩ := (hK F d j (NeZero.pos d) r hr ζ hζ (t-t0)).mpr h
    refine ⟨γ.trans σ0, comp_lift_of_fix F r d hσ0 hγ,?_⟩
    simpa only [sub_add_cancel] using actsBy_comp F r hζ hfix ht0 hu

/-- Bijection of actual lifts and exponent vectors in their affine annihilator. -/
noncomputable def lift_vector_equiv (hK : KummerDualityPrior) [NeZero d] (hr : ∀ i,0<r i) {ζ : F}
    (hζ : IsPrimitiveRoot ζ d) (τ : F ≃ₐ[ℚ] F) (hτζ : τ ζ = ζ)
    {σ0 : radField F d r ≃ₐ[ℚ] radField F d r} (hσ0 : IsLift F d r τ σ0)
    {t0 : Fin j → ZMod d} (ht0 : ActsBy F d r ζ σ0 t0) :
    Lifts F r d τ ≃ {t : Fin j → ZMod d // GeneralAnn F r d (t-t0)} := by
  classical
  let f : Lifts F r d τ → {t : Fin j → ZMod d // GeneralAnn F r d (t-t0)} := fun σ =>
    ⟨Classical.choose (actsBy_exists F r hr hζ σ.val),
      (lift_vector_iff F r hK hr hζ τ hτζ hσ0 ht0 _).mp
        ⟨σ.val,σ.property,Classical.choose_spec (actsBy_exists F r hr hζ σ.val)⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro σ σ' h
    have he := congrArg Subtype.val h
    have hact := Classical.choose_spec (actsBy_exists F r hr hζ σ.val)
    have hact' := Classical.choose_spec (actsBy_exists F r hr hζ σ'.val)
    change Classical.choose (actsBy_exists F r hr hζ σ.val) = Classical.choose (actsBy_exists F r hr hζ σ'.val) at he
    rw [he] at hact
    exact Subtype.ext (lift_injective_vector F d r ζ τ σ.property σ'.property hact hact')
  · intro t
    obtain ⟨σ,hσ,ht⟩ := (lift_vector_iff F r hK hr hζ τ hτζ hσ0 ht0 t.val).mpr t.property
    refine ⟨⟨σ,hσ⟩,Subtype.ext ?_⟩
    exact actsBy_unique F r hr hζ (Classical.choose_spec (actsBy_exists F r hr hζ σ)) ht

end Erd980
