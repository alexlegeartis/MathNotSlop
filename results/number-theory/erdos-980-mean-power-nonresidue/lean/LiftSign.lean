import RadicalProduct

namespace Erd980

open Finset
open scoped BigOperators

variable {j : ℕ}

lemma parity_dot_val {e : ℕ} [NeZero (2*e)] {V : Submodule (ZMod 2) (Binary j)}
    (t : Fin j → ZMod (2*e)) (b : V) :
    (constraintMap e V t b).val = (∑ i : Fin j, (b.val i).val * (t i).val)%2 := by
  have h : constraintMap e V t b = ((∑ i : Fin j, (b.val i).val * (t i).val : ℕ) : ZMod 2) := by
    change (∑ i : Fin j, b.val i * ZMod.castHom (dvd_mul_right 2 e) (ZMod 2) (t i)) = _
    rw [Nat.cast_sum]
    apply sum_congr rfl
    intro i _
    rw [Nat.cast_mul, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_zmod_val]
  rw [h,ZMod.val_natCast]

lemma root_half_pow {L : Type*} [Field L] {e : ℕ} (he : e≠0) {ζ : L}
    (hζ : IsPrimitiveRoot ζ (2*e)) : ζ^e = -1 := by
  exact IsPrimitiveRoot.eq_neg_one_of_two_right (hζ.pow (by omega : 0<2*e) (by omega))

/-- Actual action of a lift on the real quadratic radical indexed by b. -/
lemma quadratic_lift_sign (F : IntermediateField ℚ ℂ) {e : ℕ} (he : e≠0) [NeZero (2*e)]
    {q : Fin j → ℕ} (hq : ∀ i,(q i).Prime) {ζ : F} (hζ : IsPrimitiveRoot ζ (2*e))
    {σ : radField F (2*e) (fun i => (q i:ℚ)) ≃ₐ[ℚ] radField F (2*e) (fun i => (q i:ℚ))}
    {t : Fin j → ZMod (2*e)} (ht : ActsBy F (2*e) (fun i => (q i:ℚ)) ζ σ t)
    (b : squareSpace F hq) :
    σ (baseIncl F (2*e) (fun i => (q i:ℚ)) ⟨positiveRoot (primeProduct q (fun i => (b.val i).val)) 2,b.property⟩) =
      (-1)^(constraintMap e (squareSpace F hq) t b).val *
        baseIncl F (2*e) (fun i => (q i:ℚ)) ⟨positiveRoot (primeProduct q (fun i => (b.val i).val)) 2,b.property⟩ := by
  let r : Fin j → ℚ := fun i => (q i:ℚ)
  let L := radField F (2*e) r
  let z : L := baseIncl F (2*e) r ζ
  have hz : IsPrimitiveRoot z (2*e) := hζ.map_of_injective (baseIncl F (2*e) r).injective
  have hhalf : z^e = -1 := root_half_pow he hz
  let N := ∑ i : Fin j, (b.val i).val * (t i).val
  have hpow : ((-1 : L)^N) = (-1)^(constraintMap e (squareSpace F hq) t b).val := by
    rw [parity_dot_val]
    symm
    apply pow_eq_pow_of_modEq _ (show (-1 : L)^2=1 by ring)
    change (N%2)%2 = N%2
    exact Nat.mod_mod _ _
  rw [← binary_root_in_radField F he hq b, map_prod]
  have hfactor (i : Fin j) :
      σ (radical F (2*e) r i ^ (e*(b.val i).val)) =
      (-1 : L)^((b.val i).val * (t i).val) * radical F (2*e) r i ^ (e*(b.val i).val) := by
    rw [map_pow, ht i, mul_pow, ← pow_mul]
    change z^((t i).val*(e*(b.val i).val)) * _ = _
    rw [show (t i).val*(e*(b.val i).val) = e*((b.val i).val*(t i).val) by ring, pow_mul,hhalf]
  change (∏ i : Fin j, σ (radical F (2*e) r i ^ (e*(b.val i).val))) = (-1 : L)^(constraintMap e (squareSpace F hq) t b).val * ∏ i : Fin j, radical F (2*e) r i ^ (e*(b.val i).val)
  calc
    _ = ∏ i : Fin j, (-1 : L)^((b.val i).val * (t i).val) * radical F (2*e) r i ^ (e*(b.val i).val) := prod_congr rfl (fun i _ => hfactor i)
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hpow]

/-- Classical action on a quadratic subfield of a cyclotomic field. This is the
ordinary primitive quadratic Dirichlet character/conductor theorem, for every
positive squarefree m, independent of the selected radical pattern. -/
def QuadraticActionPrior : Prop := ∀ M : ℕ, 0<M → ∀ ξ : ℂ, IsPrimitiveRoot ξ M →
  ∀ a : ℕ, Reduced M a → ∀ τ : cyclo ξ ≃ₐ[ℚ] cyclo ξ,
    τ ⟨ξ,cyclo_root_mem ξ⟩ = ⟨ξ,cyclo_root_mem ξ⟩^a →
    ∀ m : ℕ, 0<m → Squarefree m → ∀ hm : positiveRoot (m:ℚ) 2 ∈ cyclo ξ,
      τ ⟨positiveRoot (m:ℚ) 2,hm⟩ = (quadChar (discr m) a : cyclo ξ) * ⟨positiveRoot (m:ℚ) 2,hm⟩

/-- The actual lift offset has exactly the signed parity equations in the paper. -/
theorem parity_shift_character (hQ : QuadraticActionPrior) {M a : ℕ} (hM : 0<M) (ha : Reduced M a)
    {ξ : ℂ} (hξ : IsPrimitiveRoot ξ M) {q : Fin j → ℕ} (hq : ∀ i,(q i).Prime)
    (hinj : Function.Injective q) {e : ℕ} (he : e≠0) [NeZero (2*e)] {ζ : cyclo ξ}
    (hζ : IsPrimitiveRoot ζ (2*e)) {τ : cyclo ξ ≃ₐ[ℚ] cyclo ξ}
    (hτ : τ ⟨ξ,cyclo_root_mem ξ⟩ = ⟨ξ,cyclo_root_mem ξ⟩^a)
    {σ : radField (cyclo ξ) (2*e) (fun i => (q i:ℚ)) ≃ₐ[ℚ] radField (cyclo ξ) (2*e) (fun i => (q i:ℚ))}
    (hσ : IsLift (cyclo ξ) (2*e) (fun i => (q i:ℚ)) τ σ) {t : Fin j → ZMod (2*e)}
    (ht : ActsBy (cyclo ξ) (2*e) (fun i => (q i:ℚ)) ζ σ t) (b : squareSpace (cyclo ξ) hq) :
    (-1:ℤ)^(constraintMap e (squareSpace (cyclo ξ) hq) t b).val = quadChar (discr (squarefreeProduct q b.val)) a := by
  let F := cyclo ξ
  let r : Fin j → ℚ := fun i => q i
  let L := radField F (2*e) r
  let m := squarefreeProduct q b.val
  have hm : positiveRoot (m:ℚ) 2 ∈ F := by
    change positiveRoot (squarefreeProduct q b.val : ℚ) 2 ∈ F
    rw [squarefreeProduct_cast]
    exact b.property
  let x : F := ⟨positiveRoot (m:ℚ) 2,hm⟩
  have hx : x = ⟨positiveRoot (primeProduct q (fun i => (b.val i).val)) 2,b.property⟩ := by
    apply Subtype.ext
    exact congrArg (fun y : ℚ => positiveRoot y 2) (squarefreeProduct_cast q b.val)
  have hτσ := hQ M hM ξ hξ a ha τ hτ m (squarefreeProduct_pos hq _) (squarefreeProduct_squarefree hq hinj _) hm
  have hact := quadratic_lift_sign F he hq hζ ht b
  rw [← hx] at hact
  rw [hσ x,hτσ,map_mul,map_intCast] at hact
  have hx0 : baseIncl F (2*e) r x ≠ 0 := by
    apply (map_ne_zero (baseIncl F (2*e) r)).mpr
    intro hxz
    exact positiveRoot_ne_zero (by exact_mod_cast squarefreeProduct_pos hq b.val) 2 (congrArg Subtype.val hxz)
  have heq := mul_right_cancel₀ hx0 hact.symm
  exact_mod_cast heq

end Erd980
