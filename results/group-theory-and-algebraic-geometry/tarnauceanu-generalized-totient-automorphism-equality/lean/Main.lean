import Examples
noncomputable section
namespace T13
open Nat
variable (G : Type*) [Group G] [Fintype G]

-- Equivalent subtype count, to identify the source's literal cardinal definition.
theorem phi_eq_subtype_card :
    phi G = Nat.card { g : G // orderOf g = Monoid.exponent G } := by
  rw [Nat.card_eq_fintype_card, phi, maxOrderSet, Fintype.card_subtype]

-- Known cyclic equality (included to make the answer to the original question exact).
theorem cyclic_equality [IsCyclic G] :
    phi G = Nat.card (MulAut G) := by
  rw [phi, maxOrderSet, IsCyclic.exponent_eq_card, Nat.card_eq_fintype_card,
    IsCyclic.card_orderOf_eq_totient dvd_rfl, IsCyclic.card_mulAut,
    Nat.card_eq_fintype_card]

-- General explicit E^2 choice, including the size and noncyclicity.
theorem exponent_square {H : Type*} [Group H] [Fintype H] [Nontrivial H]
    (hp : Perfect H) (hc : Complete H) :
    let E := Monoid.exponent H
    letI : NeZero (E^2*1) := ⟨Nat.mul_ne_zero (pow_ne_zero _ Monoid.exponent_ne_zero_of_finite) one_ne_zero⟩
    phi (Cyc (E^2*1) × H) = Nat.card (MulAut (Cyc (E^2*1) × H)) ∧
    ¬ IsCyclic (Cyc (E^2*1) × H) ∧
    Nat.card (Cyc (E^2*1) × H) = E^2 * Nat.card H := by
  have he : 0 < Monoid.exponent H := Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite
  letI : NeZero (Monoid.exponent H^2*1) := ⟨Nat.mul_ne_zero (pow_ne_zero _ he.ne') one_ne_zero⟩
  have h := square_family hp hc (Monoid.exponent H) 1 he one_pos dvd_rfl
  simpa only [mul_one] using h

-- Distinct positive multipliers give distinct orders in the M11 family.
theorem M11_orders_injective : Function.Injective (fun t : ℕ => 7920^3*t) := by
  intro s t e
  exact mul_left_cancel₀ (pow_ne_zero 3 (by decide : (7920 : ℕ) ≠ 0)) e

-- Abstract size argument avoids evaluating a huge finite type in the kernel.
theorem family_unbounded {H : Type} [Group H] [Fintype H] [Nontrivial H]
    (hp : Perfect H) (hc : Complete H) (N : ℕ) :
    ∃ (G : Type) (g : Group G) (f : Fintype G),
      letI := g; letI := f
      phi G = Nat.card (MulAut G) ∧ ¬ IsCyclic G ∧ N < Nat.card G := by
  let E := Monoid.exponent H
  let t := N+1
  have he : 0 < E := Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite
  have ht : 0 < t := by omega
  letI : NeZero (E^2*t) := ⟨(Nat.mul_pos (pow_pos he _) ht).ne'⟩
  have X := square_family hp hc E t he ht dvd_rfl
  refine ⟨Cyc (E^2*t) × H,inferInstance,inferInstance,X.1,X.2.1,?_⟩
  rw [X.2.2]
  have hcard : 0 < Nat.card H := by rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos
  exact (Nat.lt_succ_self N).trans_le
    ((Nat.le_mul_of_pos_left t (pow_pos he 2)).trans (Nat.le_mul_of_pos_right _ hcard))

theorem unbounded_noncyclic_equalities (prior : Nonempty M11Data) (N : ℕ) :
    ∃ (G : Type) (g : Group G) (f : Fintype G),
      letI := g; letI := f
      phi G = Nat.card (MulAut G) ∧ ¬ IsCyclic G ∧ N < Nat.card G := by
  obtain ⟨D⟩ := prior
  letI := D.simple
  exact family_unbounded D.perfect D.complete N

#print axioms T13.center_pair
#print axioms T13.commutator_pair
#print axioms T13.splitAut
#print axioms T13.card_aut_prod
#print axioms T13.strict_forces_full
#print axioms T13.missing_prime
#print axioms T13.dropPrime
#print axioms T13.extra_pair
#print axioms T13.phi_strict
#print axioms T13.phi_eq_iff
#print axioms T13.equality_criterion
#print axioms T13.strict_sq_multiple
#print axioms T13.square_family
#print axioms T13.M11Data.perfect
#print axioms T13.M11Data.complete
#print axioms T13.M11_family
#print axioms T13.noncyclic_equality_exists
#print axioms T13.phi_eq_subtype_card
#print axioms T13.cyclic_equality
#print axioms T13.exponent_square
#print axioms T13.M11_orders_injective
#print axioms T13.family_unbounded
#print axioms T13.unbounded_noncyclic_equalities
end T13
