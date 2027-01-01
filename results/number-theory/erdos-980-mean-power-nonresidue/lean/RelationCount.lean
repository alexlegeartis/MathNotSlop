import BinarySpace

namespace Erd980

open Finset

/-- Finite vectors of exponent representatives satisfying the actual Kummer relation. -/
abbrev RelationVectors (F : IntermediateField ℚ ℂ) (d : ℕ) {j : ℕ} (q : Fin j → ℕ) :=
  {u : Fin j → ZMod d // Relation F d q (fun i => (u i).val)}

variable (F : IntermediateField ℚ ℂ) [IsAbelianGalois ℚ F] [FiniteDimensional ℚ F]
variable {j : ℕ} {q : Fin j → ℕ} (hq : ∀ i, (q i).Prime) (hinj : Function.Injective q)
include hq hinj

lemma odd_relation_card {d : ℕ} [NeZero d] {ζ : ℂ} (hd : Odd d)
    (hζ : IsPrimitiveRoot ζ d) (hζF : ζ ∈ F) : Nat.card (RelationVectors F d q) = 1 := by
  haveI : Unique (RelationVectors F d q) :=
    { default := ⟨0,⟨1,by simp [primeProduct]⟩⟩
      uniq := fun u => Subtype.ext (funext fun i => by
        have hu := (odd_relation_iff F hq hinj hd hζ hζF _ (fun i => ZMod.val_lt (u.val i))).mp u.property i
        apply ZMod.val_injective d
        simpa using hu) }
  exact Nat.card_unique

/-- Binary relation vectors correspond bijectively to even-degree relations by e times parity. -/
noncomputable def even_relation_equiv {e : ℕ} [NeZero (2*e)] {ζ : ℂ} (he : e ≠ 0)
    (hζ : IsPrimitiveRoot ζ (2*e)) (hζF : ζ ∈ F) : squareSpace F hq ≃ RelationVectors F (2*e) q := by
  classical
  let f : squareSpace F hq → RelationVectors F (2*e) q := fun b => by
    let u : Fin j → ZMod (2*e) := fun i => ((e*(b.val i).val : ℕ) : ZMod (2*e))
    have hb (i : Fin j) : (u i).val = e * (b.val i).val := by
      change ((e*(b.val i).val : ℕ) : ZMod (2*e)).val = _
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
      have h := ZMod.val_lt (b.val i)
      rw [mul_comm 2 e]
      exact Nat.mul_lt_mul_of_pos_left h (Nat.pos_of_ne_zero he)
    refine ⟨u, (even_relation_iff F hq hinj he hζ hζF _ (fun i => ZMod.val_lt (u i))).mpr
      ⟨b.val,hb,b.property⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro b c h
    apply Subtype.ext
    funext i
    have heq : (f b).val i = (f c).val i := congrArg (fun u : RelationVectors F (2*e) q => u.val i) h
    have hv (r : squareSpace F hq) : ((f r).val i).val = e*(r.val i).val := by
      change ((e*(r.val i).val : ℕ) : ZMod (2*e)).val = _
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
      have h := ZMod.val_lt (r.val i)
      rw [mul_comm 2 e]
      exact Nat.mul_lt_mul_of_pos_left h (Nat.pos_of_ne_zero he)
    have hh := congrArg ZMod.val heq
    rw [hv,hv] at hh
    exact ZMod.val_injective 2 (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero he) hh)
  · intro u
    obtain ⟨b,hb,hbF⟩ := (even_relation_iff F hq hinj he hζ hζF _ (fun i => ZMod.val_lt (u.val i))).mp u.property
    refine ⟨⟨b,hbF⟩,?_⟩
    apply Subtype.ext
    funext i
    change ((e*(b i).val : ℕ) : ZMod (2*e)) = u.val i
    rw [← hb i, ZMod.natCast_zmod_val]

lemma even_relation_card {e : ℕ} [NeZero (2*e)] {ζ : ℂ} (he : e ≠ 0)
    (hζ : IsPrimitiveRoot ζ (2*e)) (hζF : ζ ∈ F) :
    Nat.card (RelationVectors F (2*e) q) = Nat.card (squareSpace F hq) :=
  Nat.card_congr (even_relation_equiv F hq hinj he hζ hζF).symm

end Erd980
