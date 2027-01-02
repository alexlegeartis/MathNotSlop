import Obstruct
import ActualOrbit
namespace Pouzet

theorem no_age {n : ℕ} {E : Type*} (H : AgeRealized n E) : n≤2 := by
  classical
  obtain ⟨f,h⟩ := ageMap_of_realized H
  exact ageMap_bound h

theorem exact_ground {n : ℕ} {E : Type*} (H : AgeRealized n E) :
    ∃ S : Finset E, S.card=2^n ∧ ∀ x : E, x∈S := by
  obtain ⟨f,h⟩ := ageMap_of_realized H
  exact ground_full h

theorem hereditary_iff (n : ℕ) : (∃ E : Type, AgeRealized n E) ↔ n≤2 := by
  constructor
  · rintro ⟨E,h⟩; exact no_age h
  · intro hn
    exact ⟨Fin (2^n),age_of_actualOrbit (actualOrbit_of_map (small_orbits n hn))⟩

theorem quotient_iff (n : ℕ) : (∃ m : ℕ, ActualOrbitRealized n m) ↔ n≤2 := by
  constructor
  · rintro ⟨m,h⟩; exact no_age (age_of_actualOrbit h)
  · intro hn
    exact ⟨2^n,actualOrbit_of_map (small_orbits n hn)⟩

theorem quotient_exact (n m : ℕ) : ActualOrbitRealized n m ↔ n≤2 ∧ m=2^n := by
  constructor
  · intro h
    have H := age_of_actualOrbit h
    obtain ⟨S,hS,hall⟩ := exact_ground H
    have eq : S=Finset.univ := Finset.eq_univ_of_forall hall
    rw [eq,Finset.card_univ,Fintype.card_fin] at hS
    exact ⟨no_age H,hS⟩
  · rintro ⟨hn,rfl⟩
    exact actualOrbit_of_map (small_orbits n hn)

end Pouzet
#print axioms Pouzet.no_age
#print axioms Pouzet.exact_ground
#print axioms Pouzet.hereditary_iff
#print axioms Pouzet.quotient_iff
#print axioms Pouzet.quotient_exact
#print axioms Pouzet.ageOrder
#print axioms Pouzet.ageMap_of_realized
#print axioms Pouzet.realized_of_ageMap
#print axioms Pouzet.orbit_ageMap
#print axioms Pouzet.orbit_hereditary
#print axioms Pouzet.actualOrbit_of_map
#print axioms Pouzet.ageMap_bound
#print axioms Pouzet.cert0
#print axioms Pouzet.cert1
#print axioms Pouzet.cert2
