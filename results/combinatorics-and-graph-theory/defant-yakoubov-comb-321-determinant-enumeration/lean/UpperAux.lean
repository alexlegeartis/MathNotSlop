import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Powerset
namespace CombAux
theorem upper {A : Type} [Fintype A] {s : ℕ}
    (W : A → Finset (Fin s)) (I : A → Finset (Fin (s*2)))
    (hc : ∀ a, (W a).card = (I a).card)
    (hi : ∀ a b, W a = W b → I a = I b → a = b) :
    Fintype.card A ≤ (3*s).choose s := by
  let f : A → {u : Finset (Fin s ⊕ Fin (s*2)) // u.card = s} :=
    fun a => ⟨(W a)ᶜ.disjSum (I a), by
      rw [Finset.card_disjSum, ← hc a, Nat.add_comm, Finset.card_add_card_compl,
        Fintype.card_fin]⟩
  have hf : Function.Injective f := by
    intro a b h
    have he : (W a)ᶜ.disjSum (I a) = (W b)ᶜ.disjSum (I b) := congrArg Subtype.val h
    obtain ⟨h₁,h₂⟩ := Finset.disjSum_inj.mp he
    exact hi a b (by simpa using congrArg (fun u : Finset (Fin s) => uᶜ) h₁) h₂
  have h := Fintype.card_le_of_injective f hf
  rw [Fintype.card_finset_len, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      show s + s*2 = 3*s by omega] at h
  exact h
end CombAux
