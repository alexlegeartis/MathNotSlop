import RootMembership

namespace Erd980

open Finset
open scoped BigOperators

variable (F : IntermediateField ℚ ℂ) [IsAbelianGalois ℚ F] [FiniteDimensional ℚ F]
variable {j : ℕ} {q : Fin j → ℕ} (hq : ∀ i, (q i).Prime) (hinj : Function.Injective q)
include hq hinj

/-- The basis of the odd-degree Kummer degree count: only the zero representative is a relation. -/
theorem odd_relation_iff {d : ℕ} {ζ : ℂ} (hd : Odd d) (hζ : IsPrimitiveRoot ζ d) (hζF : ζ ∈ F)
    (u : Fin j → ℕ) (hu : ∀ i, u i < d) : Relation F d q u ↔ ∀ i, u i = 0 := by
  have hd0 : d ≠ 0 := by obtain ⟨t,ht⟩ := hd; omega
  constructor
  · intro h
    have hm := (relation_iff_positiveRoot_mem F hd0 hζ hζF hq u).mp h
    let x : F := ⟨positiveRoot (primeProduct q u) d,hm⟩
    have hp : x^d = algebraMap ℚ F (primeProduct q u) :=
      Subtype.ext (positiveRoot_pow (primeProduct_pos hq u) hd0)
    obtain ⟨t,ht⟩ := odd_radical_rational F x (positiveRoot_im _ _) hd hp
    rw [ht, ← map_pow] at hp
    have hrat := (algebraMap ℚ F).injective hp
    intro i
    obtain ⟨v,hv⟩ := rational_power_exponents hq hinj hrat i
    exact multiple_under_bound (hu i) hv
  · intro h
    have he : primeProduct q u = 1 := by simp [primeProduct, h]
    exact ⟨1,by simp [he]⟩

/-- The square-root-in-field criterion for binary exponent patterns. -/
def BinaryRelation (F : IntermediateField ℚ ℂ) (q : Fin j → ℕ) (b : Fin j → ZMod 2) : Prop :=
  positiveRoot (primeProduct q (fun i => (b i).val)) 2 ∈ F

/-- Any even-degree Kummer relation has exponents 0 or e (d=2e); and exactly
those binary patterns whose positive square-root lies in the same field qualify. -/
theorem even_relation_iff {e : ℕ} {ζ : ℂ} (he : e ≠ 0) (hζ : IsPrimitiveRoot ζ (2*e)) (hζF : ζ ∈ F)
    (u : Fin j → ℕ) (hu : ∀ i, u i < 2*e) : Relation F (2*e) q u ↔
    ∃ b : Fin j → ZMod 2, (∀ i, u i = e * (b i).val) ∧ BinaryRelation F q b := by
  have hd0 : 2*e ≠ 0 := mul_ne_zero (by decide) he
  constructor
  · intro h
    have hm := (relation_iff_positiveRoot_mem F hd0 hζ hζF hq u).mp h
    let x : F := ⟨positiveRoot (primeProduct q u) (2*e),hm⟩
    have hp : x^(2*e) = algebraMap ℚ F (primeProduct q u) :=
      Subtype.ext (positiveRoot_pow (primeProduct_pos hq u) hd0)
    obtain ⟨t,ht⟩ := even_radical_square_rational F x (positiveRoot_im _ _) he hp
    rw [pow_mul, ht, ← map_pow] at hp
    have hrat := (algebraMap ℚ F).injective hp
    have hu' : ∀ i, u i = 0 ∨ u i = e := by
      intro i
      obtain ⟨v,hv⟩ := rational_power_exponents hq hinj hrat i
      exact multiple_under_double (hu i) hv
    let b : Fin j → ZMod 2 := fun i => if u i=0 then 0 else 1
    have hb : ∀ i, u i = e * (b i).val := by
      intro i
      rcases hu' i with hi|hi <;> simp [b,hi,he,ZMod.val_one]
    refine ⟨b,hb,?_⟩
    have hprod : primeProduct q u = (primeProduct q (fun i => (b i).val))^e := by
      rw [show u = (fun i => e*(b i).val) from funext hb, primeProduct_mul_exponent]
    let y := positiveRoot (primeProduct q (fun i => (b i).val)) 2
    have hy : y^(2*e) = (primeProduct q u : ℂ) := by
      rw [pow_mul, positiveRoot_pow (primeProduct_pos hq _) (by decide : (2:ℕ)≠0), hprod, Rat.cast_pow]
    have hxy := positiveRoot_unique (primeProduct_pos hq u) hd0 (positiveRoot_im _ _) (positiveRoot_pos (primeProduct_pos hq _) _).le hy
    unfold BinaryRelation
    rw [hxy]
    exact hm
  · rintro ⟨b,hb,hm⟩
    have hprod : primeProduct q u = (primeProduct q (fun i => (b i).val))^e := by
      rw [show u = (fun i => e*(b i).val) from funext hb, primeProduct_mul_exponent]
    let y : F := ⟨positiveRoot (primeProduct q (fun i => (b i).val)) 2,hm⟩
    have hy : y^2 = algebraMap ℚ F (primeProduct q (fun i => (b i).val)) :=
      Subtype.ext (positiveRoot_pow (primeProduct_pos hq _) (by decide))
    refine ⟨y, ?_⟩
    rw [pow_mul, hy, ← map_pow, hprod]

end Erd980
