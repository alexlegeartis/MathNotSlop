import Model
namespace Poz
lemma motif_iff_concat {A : Type*} (m : Model A) (w : List A) :
    m.motif w ↔ ∃ g : List A, m.d1 ≤ g.length ∧ g.length ≤ m.d2 ∧ w = m.P ++ g ++ m.S := by
  constructor
  · rintro ⟨hl,hu,hp,hs⟩
    unfold Model.maxLen at hu
    let j := w.length - m.S.length
    have hj : j ≤ w.length := Nat.sub_le _ _
    have hj' : m.P.length ≤ j := by unfold j; omega
    have hw : (w.take j).length = j := List.length_take_of_le hj
    have he : m.P = (w.take j).take m.P.length :=
      at_same (at_take_ambient hp (by simpa using hj' : 0 + m.P.length ≤ j))
        (at_take_self (w.take j) m.P.length (by omega))
        (List.length_take_of_le (by omega : m.P.length ≤ (w.take j).length)).symm
    have se : m.S = w.drop j := at_suffix_eq hs (by omega)
    refine ⟨(w.take j).drop m.P.length, ?_, ?_, ?_⟩
    · rw [List.length_drop, hw]; unfold j; omega
    · rw [List.length_drop, hw]; unfold j; omega
    · calc
        w = w.take j ++ w.drop j := (List.take_append_drop _ _).symm
        _ = m.P ++ (w.take j).drop m.P.length ++ m.S := by
          exact congrArg₂ List.append (by exact (List.take_append_drop m.P.length (w.take j)).symm.trans (congrArg (fun l => l ++ (w.take j).drop m.P.length) he.symm)) se.symm
  · rintro ⟨g,hg,hg',rfl⟩
    exact motif_concat m g hg hg'
end Poz
