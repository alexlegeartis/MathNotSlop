import ExactVectorSet

namespace Erd980

open Finset
open scoped BigOperators

variable {j d : ℕ}

lemma lift_equiv_acts (F : IntermediateField ℚ ℂ) (r : Fin j → ℚ)
    (hK : KummerDualityPrior) [NeZero d] (hr : ∀ i,0<r i) {ζ : F}
    (hζ : IsPrimitiveRoot ζ d) (τ : F ≃ₐ[ℚ] F) (hτζ : τ ζ = ζ)
    {σ0 : radField F d r ≃ₐ[ℚ] radField F d r} (hσ0 : IsLift F d r τ σ0)
    {t0 : Fin j → ZMod d} (ht0 : ActsBy F d r ζ σ0 t0) (σ : Lifts F r d τ) :
    ActsBy F d r ζ σ.val (lift_vector_equiv F r hK hr hζ τ hτζ hσ0 ht0 σ).val := by
  exact Classical.choose_spec (actsBy_exists F r hr hζ σ.val)

/-- Actual exponent-vector bijection to the fully explicit admissible set, with
all zero/nonzero coordinate tests preserved and full exact count. -/
theorem explicit_lift_equiv (hK : KummerDualityPrior) (hC : QuadraticConductorPrior) (hQ : QuadraticActionPrior)
    {M a : ℕ} [NeZero M] (ha : Reduced M a) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ M)
    {q : Fin j → ℕ} (hq : ∀ i,(q i).Prime) (hinj : Function.Injective q) [NeZero d]
    {ζ : cyclo ξ} (hζ : IsPrimitiveRoot ζ d) {τ : cyclo ξ ≃ₐ[ℚ] cyclo ξ}
    (hτ : τ ⟨ξ,cyclo_root_mem ξ⟩ = ⟨ξ,cyclo_root_mem ξ⟩^a) (hτζ : τ ζ = ζ)
    {σ0 : radField (cyclo ξ) d (fun i => (q i:ℚ)) ≃ₐ[ℚ] radField (cyclo ξ) d (fun i => (q i:ℚ))}
    (hσ0 : IsLift (cyclo ξ) d (fun i => (q i:ℚ)) τ σ0) {t0 : Fin j → ZMod d}
    (ht0 : ActsBy (cyclo ξ) d (fun i => (q i:ℚ)) ζ σ0 t0) :
    ∃ equiv : Lifts (cyclo ξ) (fun i => (q i:ℚ)) d τ ≃ {t : Fin j → ZMod d // AcceptVector M a d q t},
      (∀ σ, ActsBy (cyclo ξ) d (fun i => (q i:ℚ)) ζ σ.val (equiv σ).val) ∧
      Nat.card {t : Fin j → ZMod d // AcceptVector M a d q t} * relationCount M d q = d^j := by
  let F := cyclo ξ
  letI : IsAbelianGalois ℚ F := cyclo_abelian hξ
  letI : FiniteDimensional ℚ F := cyclo_finite hξ
  let r : Fin j → ℚ := fun i => (q i:ℚ)
  have hr : ∀ i,0<r i := fun i => by change (0:ℚ)<(q i:ℚ); exact_mod_cast (hq i).pos
  let e1 := lift_vector_equiv F r hK hr hζ τ hτζ hσ0 ht0
  have hζC : IsPrimitiveRoot (ζ:ℂ) d := hζ.map_of_injective (algebraMap F ℂ).injective
  have hζF : (ζ:ℂ) ∈ F := ζ.property
  have heq : ∀ t : Fin j → ZMod d, GeneralAnn F r d (t-t0) ↔ AcceptVector M a d q t := by
    intro t
    rcases Nat.even_or_odd d with ⟨e,he⟩|hodd
    · have hde : d=2*e := by omega
      clear he
      subst d
      have he0 : e≠0 := by have := NeZero.ne (2*e); omega
      rw [general_ann_is_ann,even_ann_iff F hq hinj he0 hζC hζF,map_sub,sub_eq_zero,
        even_accept_iff_constraint hC hQ (NeZero.pos M) ha hξ hq hinj he0 hζ hτ hσ0 ht0]
    · exact ⟨fun _ => Or.inl hodd,fun _ => odd_ann_all F hq hinj hodd hζC hζF _⟩
  refine ⟨e1.trans (Equiv.subtypeEquivRight heq), ?_,?_⟩
  · intro σ
    exact lift_equiv_acts F r hK hr hζ τ hτζ hσ0 ht0 σ
  · rcases Nat.even_or_odd d with ⟨e,he⟩|hodd
    · have hde : d=2*e := by omega
      clear he
      subst d
      have he0 : e≠0 := by have := NeZero.ne (2*e); omega
      exact even_accept_card hC hQ (NeZero.pos M) ha hξ hq hinj he0 hζ hτ hσ0 ht0
    · exact odd_accept_card hodd

/-- A lift is determined by the image of the primitive generator of the cyclotomic base. -/
lemma lift_iff_on_cyclo_generator {M a : ℕ} {ξ : ℂ} (τ : cyclo ξ ≃ₐ[ℚ] cyclo ξ)
    (hτ : τ ⟨ξ,cyclo_root_mem ξ⟩ = ⟨ξ,cyclo_root_mem ξ⟩^a) (r : Fin j → ℚ)
    (σ : radField (cyclo ξ) d r ≃ₐ[ℚ] radField (cyclo ξ) d r) :
    IsLift (cyclo ξ) d r τ σ ↔
    σ (baseIncl (cyclo ξ) d r ⟨ξ,cyclo_root_mem ξ⟩) = (baseIncl (cyclo ξ) d r ⟨ξ,cyclo_root_mem ξ⟩)^a := by
  constructor
  · intro h
    rw [h _,hτ,map_pow]
  · intro h x
    obtain ⟨x,hx⟩ := x
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      have hx' := Set.mem_singleton_iff.mp hx
      subst x
      rw [h,hτ,map_pow]
    | algebraMap x =>
      change σ (baseIncl (cyclo ξ) d r (algebraMap ℚ (cyclo ξ) x)) = baseIncl (cyclo ξ) d r (τ (algebraMap ℚ (cyclo ξ) x))
      rw [τ.commutes,AlgHom.commutes,σ.commutes]
    | add x y hx hy ihx ihy =>
      change σ (baseIncl (cyclo ξ) d r (⟨x,hx⟩+⟨y,hy⟩)) = baseIncl (cyclo ξ) d r (τ (⟨x,hx⟩+⟨y,hy⟩))
      rw [map_add,map_add,map_add,map_add,ihx,ihy]
    | mul x y hx hy ihx ihy =>
      change σ (baseIncl (cyclo ξ) d r (⟨x,hx⟩*⟨y,hy⟩)) = baseIncl (cyclo ξ) d r (τ (⟨x,hx⟩*⟨y,hy⟩))
      rw [map_mul,map_mul,map_mul,map_mul,ihx,ihy]
    | inv x hx ih =>
      change σ (baseIncl (cyclo ξ) d r (⟨x,hx⟩⁻¹)) = baseIncl (cyclo ξ) d r (τ (⟨x,hx⟩⁻¹))
      rw [map_inv₀,map_inv₀,map_inv₀,map_inv₀,ih]

end Erd980
