import Triple
namespace FA

/-- On one target fibre, first-entry length orders distinct representations
strictly. The checked three-ordered-collision obstruction forbids three distinct
members. -/
theorem fibre_two_choices {u v w : Word} (M : MSHyp u v w) {t : Word}
    {p q : Fibre (component u v w) t} (hn : p≠q)
    (z : Fibre (component u v w) t) : z=p ∨ z=q := by
  by_contra H
  have hzp : z≠p := fun h=>H (Or.inl h)
  have hzq : z≠q := fun h=>H (Or.inr h)
  let L (a : Fibre (component u v w) t) := (x a.val).length
  have neL {a b : Fibre (component u v w) t} (h : a≠b) : L a≠L b :=
    first_lengths_ne (a.property.trans b.property.symm) (fun h'=>h (Subtype.ext h'))
  have bad (a b c : Fibre (component u v w) t) (h1 : L a<L b) (h2 : L b<L c) : False :=
    three_ordered_impossible M (a.property.trans b.property.symm) (b.property.trans c.property.symm) h1 h2
  rcases lt_or_gt_of_ne (neL hn) with hpq|hqp
  · rcases lt_or_gt_of_ne (neL hzp) with hzp'|hpz
    · exact bad z p q hzp' hpq
    · rcases lt_or_gt_of_ne (neL hzq) with hzq'|hqz
      · exact bad p z q hpz hzq'
      · exact bad p q z hpq hqz
  · rcases lt_or_gt_of_ne (neL hzq) with hzq'|hqz
    · exact bad z q p hzq' hqp
    · rcases lt_or_gt_of_ne (neL hzp) with hzp'|hpz
      · exact bad q z p hqz hzp'
      · exact bad q p z hqp hpz

/-- The published two-preimage bound, now proved internally rather than used as
an external hypothesis. Empty, one-member and two-member fibres are explicit. -/
theorem ms_bound_proved : MSBound := by
  classical
  intro u v w M t
  let F := Fibre (component u v w) t
  by_cases h : Nonempty F
  · obtain ⟨p⟩ := h
    by_cases h2 : ∃ q : F,q≠p
    · obtain ⟨q,hq⟩ := h2
      let code (z : F) : Bool := if z=p then false else true
      refine ⟨⟨code,?_⟩⟩
      intro z z' he
      rcases fibre_two_choices M hq.symm z with hz|hz <;>
        rcases fibre_two_choices M hq.symm z' with hz'|hz' <;>
        rw [hz,hz'] at he ⊢ <;> simp [code,hq] at he ⊢
    · refine ⟨⟨fun _=>false,?_⟩⟩
      intro z z' _
      have E (a : F) : a=p := by
        by_contra H
        exact h2 ⟨a,H⟩
      exact (E z).trans (E z').symm
  · exact ⟨⟨fun _=>false,fun z _ _=>False.elim (h ⟨z⟩)⟩⟩

end FA
