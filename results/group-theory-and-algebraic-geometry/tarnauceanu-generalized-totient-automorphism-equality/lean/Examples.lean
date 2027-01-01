import Count
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Algebra.Group.TypeTags.Finite
noncomputable section
namespace T13
open Nat
variable {H : Type*} [Group H] [Fintype H]

lemma strict_sq_multiple {E n t : ℕ} (hn : 0 < n) (hE : E ≠ 0)
    (ht : 0 < t) (hd : E ∣ n) : Strict (n^2*t) E := by
  intro p hp pd
  have P := hp.factorization_pos_of_dvd hE pd
  have L := fac_le hE hn.ne' hd p
  rw [Nat.factorization_mul (pow_ne_zero _ hn.ne') ht.ne', Nat.factorization_pow]
  simp only [Finsupp.add_apply, Finsupp.nsmul_apply, nsmul_eq_mul]
  omega

lemma pow_dvd_multiple {E n t : ℕ} (hd : E ∣ n) : E ∣ n^2*t := by
  exact dvd_trans hd (dvd_mul_of_dvd_left (by simp [pow_two]) t)

lemma noncyclic_product (C : Type*) [Group C] [Nontrivial H] (hp : Perfect H) :
    ¬ IsCyclic (C × H) := by
  intro cyc
  haveI : IsCyclic H := isCyclic_right_of_prod C H
  have hc : commutator H = ⊥ := commutator_eq_bot H
  exact (bot_ne_top : (⊥ : Subgroup H) ≠ ⊤) (hc.symm.trans hp)

abbrev Cyc (m : ℕ) := Multiplicative (ZMod m)
lemma card_cyc (m : ℕ) [NeZero m] : Fintype.card (Cyc m) = m := by
  rw [Fintype.card_multiplicative, ZMod.card]
lemma nat_card_cyc (m : ℕ) [NeZero m] : Nat.card (Cyc m) = m := by
  rw [Nat.card_eq_fintype_card, card_cyc]

theorem square_family [Nontrivial H] (hp : Perfect H) (hc : Complete H)
    (n t : ℕ) (hn : 0 < n) (ht : 0 < t) (hd : Monoid.exponent H ∣ n) :
    letI : NeZero (n^2*t) := ⟨(Nat.mul_pos (pow_pos hn _) ht).ne'⟩
    phi (Cyc (n^2*t) × H) = Nat.card (MulAut (Cyc (n^2*t) × H)) ∧
    ¬ IsCyclic (Cyc (n^2*t) × H) ∧
    Nat.card (Cyc (n^2*t) × H) = n^2*t * Nat.card H := by
  letI : NeZero (n^2*t) := ⟨(Nat.mul_pos (pow_pos hn _) ht).ne'⟩
  have he : Monoid.exponent H ≠ 0 := Monoid.exponent_ne_zero_of_finite
  have d : Monoid.exponent H ∣ Fintype.card (Cyc (n^2*t)) := by
    rw [card_cyc]
    exact pow_dvd_multiple hd
  refine ⟨(equality_criterion (Cyc (n^2*t)) H hp hc d).2 ?_,
    noncyclic_product (Cyc (n^2*t)) hp, ?_⟩
  · rw [card_cyc]
    exact strict_sq_multiple hn he ht hd
  · rw [Nat.card_prod, nat_card_cyc]

-- The external result is solely the classical existence of the Mathieu simple group
-- of order 7920 with trivial outer automorphism group; not the desired counterexample.
-- Nonabelian simplicity and outer triviality are established ATLAS data.
structure M11Data where
  H : Type
  group : Group H
  finite : Fintype H
  card_eq : @Nat.card H = 7920
  simple : @IsSimpleGroup H group
  nonabelian : ¬ @IsMulCommutative H group.toMul
  inner : Function.Surjective (@MulAut.conj H group : H → @MulAut H group.toMul)
attribute [instance] M11Data.group M11Data.finite

lemma M11Data.perfect (D : M11Data) : Perfect D.H := by
  letI := D.simple
  rcases (inferInstance : (commutator D.H).Normal).eq_bot_or_eq_top with h|h
  · exact False.elim (D.nonabelian ((commutator_eq_bot_iff D.H).1 h))
  · exact h

lemma M11Data.complete (D : M11Data) : Complete D.H := by
  letI := D.simple
  refine ⟨?_,D.inner⟩
  rcases (inferInstance : (Subgroup.center D.H).Normal).eq_bot_or_eq_top with h|h
  · exact h
  · exact False.elim (D.nonabelian (Subgroup.center_eq_top_iff.1 h))

-- With this single established prior input we realize infinitely many distinct orders,
-- including the exact explicit multiplier 7920^2.
theorem M11_family (D : M11Data) (t : ℕ) (ht : 0 < t) :
    letI : NeZero (7920^2*t) := ⟨(Nat.mul_pos (by decide : 0<7920^2) ht).ne'⟩
    phi (Cyc (7920^2*t) × D.H) = Nat.card (MulAut (Cyc (7920^2*t) × D.H)) ∧
    ¬ IsCyclic (Cyc (7920^2*t) × D.H) ∧
    Nat.card (Cyc (7920^2*t) × D.H) = 7920^3*t := by
  letI : NeZero (7920^2*t) := ⟨(Nat.mul_pos (by decide : 0<7920^2) ht).ne'⟩
  letI := D.simple
  have hdiv : Monoid.exponent D.H ∣ 7920 := by
    rw [← D.card_eq]
    exact Group.exponent_dvd_nat_card
  have H := square_family D.perfect D.complete 7920 t (by decide) ht hdiv
  refine ⟨H.1,H.2.1,?_⟩
  rw [H.2.2,D.card_eq]
  ring

-- Explicit universe-zero existential version of the original question.
theorem noncyclic_equality_exists (prior : Nonempty M11Data) :
    ∃ (G : Type) (g : Group G) (f : Fintype G),
      letI := g; letI := f
      phi G = Nat.card (MulAut G) ∧ ¬ IsCyclic G := by
  obtain ⟨D⟩ := prior
  have E := M11_family D 1 (by decide)
  letI : NeZero (7920^2*1) := ⟨by decide⟩
  exact ⟨Cyc (7920^2*1) × D.H,inferInstance,inferInstance,E.1,E.2.1⟩

end T13
