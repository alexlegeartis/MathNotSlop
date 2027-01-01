import RelationCount
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Pi

namespace Erd980

open Finset
open scoped BigOperators

variable {j : ℕ}

/-- The nondegenerate coordinate pairing, restricted to the squareclass subspace. -/
noncomputable def pairMap (V : Submodule (ZMod 2) (Binary j)) : Binary j →ₗ[ZMod 2] Module.Dual (ZMod 2) V where
  toFun t :=
    { toFun b := ∑ i : Fin j, b.val i * t i
      map_add' b c := by simp [add_mul, Finset.sum_add_distrib, Pi.add_apply]
      map_smul' r b := by
        simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          mul_assoc, Finset.mul_sum] }
  map_add' t u := by ext b; simp [mul_add, Finset.sum_add_distrib, Pi.add_apply]
  map_smul' r t := by
    ext b
    change (∑ i : Fin j, b.val i * (r*t i)) = r * (∑ i : Fin j, b.val i*t i)
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    ring

@[simp] lemma pairMap_apply (V : Submodule (ZMod 2) (Binary j)) (t : Binary j) (b : V) :
    pairMap V t b = ∑ i : Fin j, b.val i * t i := rfl

/-- Every functional on V extends, hence is the dot product with a coordinate vector. -/
lemma pairMap_surjective (V : Submodule (ZMod 2) (Binary j)) : Function.Surjective (pairMap V) := by
  intro χ
  obtain ⟨g,hg⟩ := LinearMap.exists_extend χ
  let t : Binary j := fun i => g (Pi.single i (1 : ZMod 2))
  refine ⟨t,?_⟩
  ext b
  have hh := DFunLike.congr_fun hg b
  change g b.val = χ b at hh
  rw [pairMap_apply, ← hh]
  conv_rhs => rw [← Finset.univ_sum_single b.val, map_sum]
  apply sum_congr rfl
  intro i _
  change b.val i * g (Pi.single i (1 : ZMod 2)) = g (Pi.single i (b.val i))
  have he : Pi.single i (b.val i) = b.val i • Pi.single i (1 : ZMod 2) := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [he,map_smul,smul_eq_mul]

/-- Parity reduction of exponent vectors in Z/(2e). -/
noncomputable def parityMap (e : ℕ) : (Fin j → ZMod (2*e)) →+ Binary j where
  toFun t i := ZMod.castHom (dvd_mul_right 2 e) (ZMod 2) (t i)
  map_zero' := by ext i; simp
  map_add' t u := by ext i; simp [Pi.add_apply, map_add]

lemma parityMap_surjective (e : ℕ) : Function.Surjective (parityMap (j := j) e) := by
  intro t
  have h := ZMod.castHom_surjective (dvd_mul_right 2 e)
  choose v hv using (fun i => h (t i))
  exact ⟨v,funext hv⟩

/-- The finite vector of even-degree parity constraints as a single additive map. -/
noncomputable def constraintMap (e : ℕ) (V : Submodule (ZMod 2) (Binary j)) :
    (Fin j → ZMod (2*e)) →+ Module.Dual (ZMod 2) V :=
  (pairMap V).toAddMonoidHom.comp (parityMap e)

lemma constraintMap_surjective (e : ℕ) (V : Submodule (ZMod 2) (Binary j)) :
    Function.Surjective (constraintMap e V) := (pairMap_surjective V).comp (parityMap_surjective e)

/-- All fibers of a surjective additive map between finite groups have equal cardinality. -/
noncomputable def fiberEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    (hf : Function.Surjective f) (x y : B) : {a : A // f a = x} ≃ {a : A // f a = y} := by
  classical
  let a := Classical.choose (hf (y-x))
  have ha : f a = y-x := Classical.choose_spec (hf (y-x))
  exact {
    toFun := fun b => ⟨b.val+a,by rw [map_add,b.property,ha]; abel⟩
    invFun := fun c => ⟨c.val-a,by rw [map_sub,c.property,ha]; abel⟩
    left_inv := fun b => Subtype.ext (add_sub_cancel_right b.val a)
    right_inv := fun c => Subtype.ext (sub_add_cancel c.val a) }

lemma fiber_card_mul {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Finite A] [Finite B]
    (f : A →+ B) (hf : Function.Surjective f) (w : B) :
    Nat.card {a : A // f a = w} * Nat.card B = Nat.card A := by
  classical
  letI : Fintype A := Fintype.ofFinite A
  letI : Fintype B := Fintype.ofFinite B
  letI (b : B) : Fintype {a : A // f a = b} := Fintype.ofFinite _
  have hc : ∀ b : B, Fintype.card {a : A // f a = b} = Fintype.card {a : A // f a = w} :=
    fun b => Fintype.card_congr (fiberEquiv f hf b w)
  simp only [Nat.card_eq_fintype_card]
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv f), Fintype.card_sigma]
  simp [hc, mul_comm]

lemma dual_card_eq (V : Submodule (ZMod 2) (Binary j)) :
    Nat.card (Module.Dual (ZMod 2) V) = Nat.card V := by
  classical
  letI : Fintype V := Fintype.ofFinite V
  letI : Finite (Module.Dual (ZMod 2) V) := Finite.of_injective _ DFunLike.coe_injective
  letI : Fintype (Module.Dual (ZMod 2) V) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2) (V := Module.Dual (ZMod 2) V),
    Subspace.dual_finrank_eq, ← Module.card_eq_pow_finrank (K := ZMod 2) (V := V)]

/-- The even-degree affine parity equations have exactly d^j/|V| solutions;
the product form avoids any division or rounding issue. -/
theorem constraint_card (e : ℕ) [NeZero (2*e)] (V : Submodule (ZMod 2) (Binary j))
    (χ : Module.Dual (ZMod 2) V) :
    Nat.card {t : Fin j → ZMod (2*e) // constraintMap e V t = χ} * Nat.card V = (2*e)^j := by
  letI : Finite (Module.Dual (ZMod 2) V) := Finite.of_injective _ DFunLike.coe_injective
  rw [← dual_card_eq V, fiber_card_mul _ (constraintMap_surjective e V)]
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card]

end Erd980
