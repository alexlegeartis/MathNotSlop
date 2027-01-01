import Model
namespace Matejicka
theorem exact_cuts {c : ℝ} (l : LowerCutoff c) (u : UpperCutoff c) (x : ℝ) :
    (LowerCutoff x ↔ 0 < x ∧ x ≤ c) ∧ (UpperCutoff x ↔ c ≤ x) := by
  constructor
  · constructor
    · intro h
      refine ⟨h.1, le_of_not_gt (fun e => ?_)⟩
      exact (lt_asymm (h.2 c x l.1 e le_rfl) (u.2 c x le_rfl e))
    · rintro ⟨hx,hxc⟩
      exact ⟨hx,fun a b ha hab hb => l.2 a b ha hab (hb.trans hxc)⟩
  · constructor
    · intro h
      apply le_of_not_gt
      intro e
      exact lt_asymm (l.2 x c h.1 e le_rfl) (h.2 x c le_rfl e)
    · intro h
      exact ⟨lt_of_lt_of_le u.1 h,fun a b ha hab => u.2 a b (h.trans ha) hab⟩
end Matejicka
