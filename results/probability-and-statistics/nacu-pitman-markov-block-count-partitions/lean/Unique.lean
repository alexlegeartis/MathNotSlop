import History
namespace EPPF
lemma canonical_unique {n k : ℕ} {f g : Fin n → Fin k}
    (hf : canonical f) (hg : canonical g)
    (h : ∀ i j, f i = f j ↔ g i = g j) : f = g := by
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rcases lt_trichotomy (f i) (g i) with lt|eq|gt
    · obtain ⟨s,hs,e⟩ := hg.2 _ _ lt i rfl
      exact (lt.ne (e.symm.trans ((h s i).mp ((ih s hs).trans e)))).elim
    · exact eq
    · obtain ⟨s,hs,e⟩ := hf.2 _ _ gt i rfl
      exact (gt.ne (e.symm.trans ((h s i).mpr ((ih s hs).symm.trans e)))).elim
end EPPF
