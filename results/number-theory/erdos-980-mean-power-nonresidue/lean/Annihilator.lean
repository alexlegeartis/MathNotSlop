import Pairing

namespace Erd980

open Finset
open scoped BigOperators

variable {j d : ℕ}

noncomputable def dot (u t : Fin j → ZMod d) : ZMod d := ∑ i : Fin j, u i * t i

/-- The generic Kummer pairing's annihilator on actual relation vectors. -/
def Ann (F : IntermediateField ℚ ℂ) (q : Fin j → ℕ) (d : ℕ) (t : Fin j → ZMod d) : Prop :=
  ∀ u : Fin j → ZMod d, Relation F d q (fun i => (u i).val) → dot u t = 0

lemma odd_ann_all (F : IntermediateField ℚ ℂ) [IsAbelianGalois ℚ F] [FiniteDimensional ℚ F]
    {q : Fin j → ℕ} (hq : ∀ i, (q i).Prime) (hinj : Function.Injective q) [NeZero d]
    {ζ : ℂ} (hd : Odd d) (hζ : IsPrimitiveRoot ζ d) (hζF : ζ ∈ F) (t : Fin j → ZMod d) :
    Ann F q d t := by
  intro u hu
  have hh := (odd_relation_iff F hq hinj hd hζ hζF _ (fun i => ZMod.val_lt (u i))).mp hu
  have he : u = 0 := funext (fun i => ZMod.val_injective d (by simpa using hh i))
  simp [dot, he]

lemma mul_half_zero_iff (e : ℕ) (he : e ≠ 0) [NeZero (2*e)] (z : ZMod (2*e)) :
    (e : ZMod (2*e))*z=0 ↔ ZMod.castHom (dvd_mul_right 2 e) (ZMod 2) z=0 := by
  conv_lhs => rw [← ZMod.natCast_zmod_val z, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
  generalize z.val = v
  rw [mul_comm 2 e, Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero he)]

noncomputable def scaleBinary (e : ℕ) (b : Binary j) : Fin j → ZMod (2*e) :=
  fun i => ((e*(b i).val : ℕ) : ZMod (2*e))

lemma scaleBinary_val (e : ℕ) (he : e ≠ 0) (b : Binary j) (i : Fin j) :
    (scaleBinary e b i).val = e * (b i).val := by
  rw [scaleBinary, ZMod.val_natCast, Nat.mod_eq_of_lt]
  rw [mul_comm 2 e]
  exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt (b i)) (Nat.pos_of_ne_zero he)

lemma dot_scale_iff (e : ℕ) (he : e ≠ 0) [NeZero (2*e)] (b : Binary j) (t : Fin j → ZMod (2*e)) :
    dot (scaleBinary e b) t = 0 ↔ ∑ i : Fin j, b i * (parityMap e t) i = 0 := by
  have hr : dot (scaleBinary e b) t = (e:ZMod (2*e))*∑ i : Fin j, ((b i).val : ZMod (2*e))*t i := by
    rw [dot, Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    simp [scaleBinary, mul_assoc]
  rw [hr, mul_half_zero_iff e he, map_sum]
  change (∑ i : Fin j, (ZMod.castHom (dvd_mul_right 2 e) (ZMod 2)) (((b i).val : ZMod (2*e))*t i)) = 0 ↔ _
  simp only [map_mul, map_natCast, ZMod.natCast_zmod_val, parityMap, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk]

/-- The actual even-degree Kummer annihilator is exactly the homogeneous parity system. -/
theorem even_ann_iff (F : IntermediateField ℚ ℂ) [IsAbelianGalois ℚ F] [FiniteDimensional ℚ F]
    {q : Fin j → ℕ} (hq : ∀ i, (q i).Prime) (hinj : Function.Injective q)
    {e : ℕ} [NeZero (2*e)] {ζ : ℂ} (he : e ≠ 0) (hζ : IsPrimitiveRoot ζ (2*e)) (hζF : ζ ∈ F)
    (t : Fin j → ZMod (2*e)) : Ann F q (2*e) t ↔ constraintMap e (squareSpace F hq) t = 0 := by
  constructor
  · intro h
    ext b
    change (∑ i : Fin j, b.val i * (parityMap e t) i) = 0
    apply (dot_scale_iff e he b.val t).mp
    apply h
    exact (even_relation_iff F hq hinj he hζ hζF _ (fun i => ZMod.val_lt (scaleBinary e b.val i))).mpr
      ⟨b.val,scaleBinary_val e he b.val,b.property⟩
  · intro ht u hu
    obtain ⟨b,hb,hrel⟩ := (even_relation_iff F hq hinj he hζ hζF _
      (fun i => ZMod.val_lt (u i))).mp hu
    have heq : u = scaleBinary e b := by
      funext i
      exact ZMod.val_injective _ ((hb i).trans (scaleBinary_val e he b i).symm)
    rw [heq]
    apply (dot_scale_iff e he b t).mpr
    have hh := DFunLike.congr_fun ht (⟨b,hrel⟩ : squareSpace F hq)
    exact hh

/-- An arbitrary genuine lift gives an affine translate of the homogeneous
annihilator, with the exact predicted cardinality. -/
theorem even_coset_count (F : IntermediateField ℚ ℂ) [IsAbelianGalois ℚ F] [FiniteDimensional ℚ F]
    {q : Fin j → ℕ} (hq : ∀ i, (q i).Prime) (hinj : Function.Injective q)
    {e : ℕ} [NeZero (2*e)] {ζ : ℂ} (he : e ≠ 0) (hζ : IsPrimitiveRoot ζ (2*e)) (hζF : ζ ∈ F)
    (t0 : Fin j → ZMod (2*e)) :
    Nat.card {t : Fin j → ZMod (2*e) // Ann F q (2*e) (t-t0)} * Nat.card (squareSpace F hq) = (2*e)^j := by
  have heq : ∀ t : Fin j → ZMod (2*e), Ann F q (2*e) (t-t0) ↔
    constraintMap e (squareSpace F hq) t = constraintMap e (squareSpace F hq) t0 := by
    intro t
    rw [even_ann_iff F hq hinj he hζ hζF, map_sub, sub_eq_zero]
  let equiv : {t : Fin j → ZMod (2*e) // Ann F q (2*e) (t-t0)} ≃
    {t : Fin j → ZMod (2*e) // constraintMap e (squareSpace F hq) t = constraintMap e (squareSpace F hq) t0} :=
    Equiv.subtypeEquivRight heq
  rw [Nat.card_congr equiv]
  exact constraint_card e _ _

end Erd980
