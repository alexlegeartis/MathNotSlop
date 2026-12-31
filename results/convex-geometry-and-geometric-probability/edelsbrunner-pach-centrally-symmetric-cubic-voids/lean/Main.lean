import Count
namespace Void
open Set
/-- Uniform in N, with 1/128 as the explicit lower constant. -/
theorem edelsbrunner_pach (duality : AlexanderNerve) :
    ∃ X : Set P, IsCompact X ∧ Convex ℝ X ∧ (interior X).Nonempty ∧
      (∃ o : P, ∀ x : P, x ∈ X ↔ o + o - x ∈ X) ∧
      ∀ N : ℕ, 128 ≤ N → ∃ v : Fin N → P, Function.Injective v ∧
        ∃ h : ℕ, Nonempty (↥(Holes (fun i => Cells X (v i))) ≃ Fin h) ∧
          N^3 ≤ 128*h ∧ h ≤ N^3 := by
  refine ⟨K,kc,kv,ki,⟨(0,-50,0),?_⟩,?_⟩
  · intro x
    have e : (0,-50,0) + (0,-50,0) - x = flip x := by ext <;> simp [flip] <;> norm_num
    rw [e]
    exact ⟨Void.symm,fun h => by simpa [flip] using Void.symm h⟩
  intro N hn
  let a := Scale.choose N (by omega)
  let t := N/3
  obtain ⟨h,hh,code,sound,onto⟩ := duality (a.fam t)
    (fun i => translateC _) (fun i => translateV _) (fun i => translateN _)
  exact ⟨a.loc t,a.loc_inj t,h,hh,cubic hn (count (a.rainbow t) (by omega) code sound),
    upper code onto⟩
#print axioms edelsbrunner_pach
#print axioms Scale.hits
#print axioms Scale.unique
#print axioms Scale.rainbow
#print axioms count
#print axioms kv
#print axioms kc
#print axioms ki
#print axioms member
#print axioms Scale.loc_inj
#print axioms cocycle
#print axioms recover
#print axioms cubic
#print axioms upper
