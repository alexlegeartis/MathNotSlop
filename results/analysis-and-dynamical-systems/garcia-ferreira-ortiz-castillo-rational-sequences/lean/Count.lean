import Mathlib.Order.Interval.Set.Nat
import Mathlib.Tactic.SplitIfs
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat
open Set
namespace RationalSeq
lemma countGate {X : Type*} {D : Set X} {n : ℕ} (hn : 0<n)
    (U : ℕ → Prop) (g : X → ℕ)
    (hi : InjOn g D) (hr : ∀ x ∈ D, g x < 2*n)
    (he : ∀ j, n ≤ j → j < 2*n → (j ∈ g '' D ↔ ¬U (2*n-1)))
    (h0 : 0 ∈ g '' D) :
    D.Finite ∧ (D.ncard ≤ n ↔ U (2*n-1)) := by
  have hb : g '' D ⊆ Iio (2*n) := by
    rintro _ ⟨x,hx,rfl⟩
    exact hr x hx
  have hf := (finite_Iio _).subset hb
  refine ⟨Finite.of_finite_image hf hi,?_⟩
  rw [← ncard_image_of_injOn hi]
  constructor
  · intro h
    by_contra hu
    let f := fun i : ℕ => if i=0 then 0 else n+i-1
    have l : (Iio (n+1) : Set ℕ).ncard ≤ (g '' D).ncard := by
      refine ncard_le_ncard_of_injOn f ?_ ?_ hf
      · intro i hi'
        change i<n+1 at hi'
        dsimp [f]
        split
        · exact h0
        · exact (he _ (by omega) (by omega)).mpr hu
      · intro i _ j _ e
        dsimp [f] at e
        split_ifs at e <;> omega
    simp at l
    omega
  · intro hu
    have sub : g '' D ⊆ Iio n := by
      intro j hj
      exact lt_of_not_ge fun e => (he j e (hb hj)).mp hj hu
    simpa using ncard_le_ncard sub (finite_Iio n)
lemma alternatingGate {n : ℕ} (hn : 0<n) (U : ℕ → Prop) (hm : ∀ i j, i≤j → U i → U j) :
    (U (2*n-1) ∧ ¬U 0 ∧ ∀ j, 0<j → j<n → ¬U (2*j-1) → ¬U (2*j)) ↔
      ∃ j<n, U (2*j+1) ∧ ¬U (2*j) := by
  classical
  constructor
  · rintro ⟨hl,h0,ha⟩
    have e : ∃ j, U (2*j+1) := ⟨n-1,by rwa [show 2*(n-1)+1=2*n-1 by omega]⟩
    let j := Nat.find e
    have hj : j ≤ n-1 := Nat.find_min' e (by rwa [show 2*(n-1)+1=2*n-1 by omega])
    refine ⟨j,by omega,Nat.find_spec e,?_⟩
    by_cases hz : j=0
    · simpa [hz] using h0
    apply ha j (by omega) (by omega)
    have hp : ¬U (2*(j-1)+1) := Nat.find_min e (show j-1<j by omega)
    rwa [show 2*(j-1)+1=2*j-1 by omega] at hp
  · rintro ⟨j,hj,hp,hq⟩
    refine ⟨hm _ _ (by omega) hp,fun h => hq (hm _ _ (by omega) h),?_⟩
    intro k hk hkn h1 h2
    by_cases t : k ≤ j
    · exact hq (hm _ _ (by omega) h2)
    · exact h1 (hm _ _ (by omega) hp)
end RationalSeq
