import Model
namespace Poz
lemma reach_good {A : Type*} (m : Model A) (P : List A → Prop)
    (terminal : ∀ w, m.good w → ¬ m.live w → P w)
    (back : ∀ w, m.live w → (∃ x, P (w ++ [x])) → P w) :
    ∀ w, m.good w → P w := by
  have aux (v : List A) : ∀ w, m.good w → ¬ m.live (w ++ v) → P w := by
    induction v with
    | nil =>
      intro w hw hn
      exact terminal w hw (by simpa using hn)
    | cons x v ih =>
      intro w hw hn
      by_cases hl : m.live w
      · apply back w hl
        exact ⟨x, ih _ (good_append_single hl x) (by simpa using hn)⟩
      · exact terminal w hw hl
  obtain ⟨v,hv⟩ := motif_exists m
  intro w hw
  exact aux v w hw fun hl => hl v w.length hv (at_append_right v w)
end Poz
