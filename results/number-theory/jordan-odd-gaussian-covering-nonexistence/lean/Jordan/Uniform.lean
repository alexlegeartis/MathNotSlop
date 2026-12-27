import Jordan.Gaussian
import Jordan.Geometric

namespace Jordan
open Finset
open scoped Classical
noncomputable section

def uniform (X : Type) [Fintype X] [Nonempty X] : Law X :=
  Law.weighted univ (fun _ => 1 / ↑(Fintype.card X))
    (fun _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _))
    (by
      have h := Fintype.card_pos (α := X)
      simp only [sum_const,card_univ,nsmul_eq_mul]
      field_simp)

lemma uniform_map {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Fintype X] [Fintype Y] (f : X →+ Y) (hf : Function.Surjective f) (y : Y) :
    (uniform X).ev (fun x => hit (f x = y)) = 1 / ↑(Fintype.card Y) := by
  let u := uniform X
  have he (z : Y) :
      u.ev (fun x => hit (f x = z)) = u.ev (fun x => hit (f x = y)) := by
    obtain ⟨a,ha⟩ := hf (y-z)
    refine Fintype.sum_equiv (Equiv.addRight a)
      (fun x => 1/(Fintype.card X : ℚ) * hit (f x = z))
      (fun x => 1/(Fintype.card X : ℚ) * hit (f x = y)) ?_
    intro x
    have h : f (x+a) = y ↔ f x = z := by
      rw [map_add, ha, ← eq_sub_iff_add_eq, sub_sub_cancel]
    simp only [Equiv.coe_addRight,h]
  have h1 : (∑ z, u.ev (fun x => hit (f x = z))) = 1 := by
    rw [← u.sum]
    have aux (x) : (∑ z, hit (f x = z)) = 1 := by
      rw [sum_eq_single_of_mem (f x) (mem_univ _)]
      · exact hit_yes rfl
      intro z _ hz
      exact hit_no (Ne.symm hz)
    simp only [aux,u.const]
  rw [sum_congr rfl (fun z _ => he z), sum_const,card_univ,nsmul_eq_mul,mul_comm] at h1
  exact (eq_div_iff (by exact_mod_cast Fintype.card_pos.ne')).mpr h1

/-- Sample representatives modulo a fixed prime power. Reduction to any
smaller exponent is a surjective additive map and has equal-sized fibers. -/
lemma residues {A : J} {n : ℕ} (hn : Ideal.absNorm A = 4*n+1) (L : ℕ) :
    ∃ u : Law G, ∀ a ≤ L, 0 < a → ∀ z : G,
      u.ev (fun x => hit (x-z ∈ A^a)) ≤ 3/4 * tail n a := by
  have hN (a : ℕ) : Ideal.absNorm (A^a) = (4*n+1)^a := by rw [map_pow, hn]
  have hf (a : ℕ) : Finite (G ⧸ A^a) :=
    (Ideal.absNorm_ne_zero_iff _).mp (by rw [hN]; positivity)
  letI := Fintype.ofFinite (G ⧸ A^L)
  let m := Ideal.Quotient.mk (A^L)
  choose rep hr using (show Function.Surjective m from Ideal.Quotient.mk_surjective)
  refine ⟨(uniform (G ⧸ A^L)).map rep, ?_⟩
  intro a ha ha' z
  letI := Fintype.ofFinite (G ⧸ A^a)
  have hle : A^L ≤ A^a := Ideal.dvd_iff_le.mp (pow_dvd_pow _ ha)
  let f := Ideal.Quotient.factor hle
  let b := Ideal.Quotient.mk (A^a) z
  have he (x) : rep x - z ∈ A^a ↔ f x = b := by
    rw [← Ideal.Quotient.eq]
    have aux : f (m (rep x)) = Ideal.Quotient.mk (A^a) (rep x) :=
      Ideal.Quotient.factor_mk hle _
    rw [hr x] at aux
    rw [← aux]
  change (uniform (G ⧸ A^L)).ev (fun x => hit (rep x - z ∈ A^a)) ≤ _
  simp only [he]
  have H := uniform_map f.toAddMonoidHom (Ideal.Quotient.factor_surjective hle) b
  have hc : Fintype.card (G ⧸ A^a) = (4*n+1)^a := by
    rw [← Nat.card_eq_fintype_card, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, hN]
  rw [hc] at H
  refine H.le.trans ?_
  cases a with
  | zero => omega
  | succ a =>
    simp only [tail, Q]
    push_cast
    apply le_of_eq
    field_simp

end
end Jordan
