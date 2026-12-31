import Grid
namespace Void
noncomputable section
abbrev Cells (X : Set P) (v : P) := {p : P | p-v ∈ X}
variable {N : ℕ}
def tri (F : Fin N → Set P) (i j k : Fin N) : Prop :=
  ∃ p, p ∈ F i ∧ p ∈ F j ∧ p ∈ F k
structure Rainbow (F : Fin N → Set P) (t : ℕ) : Prop where
  hit : ∀ i j k : Fin N, i.val < t → t ≤ j.val → j.val < 2*t → 2*t ≤ k.val → tri F i j k
  strict : ∀ i j k l : Fin N, i.val < t → t ≤ j.val → j.val < 2*t → 2*t ≤ k.val →
    ∀ p : P, p ∈ F i → p ∈ F j → p ∈ F k → p ∈ F l → l=i ∨ l=j ∨ l=k
namespace Scale
variable (a : Scale N) (t : ℕ)
def loc (i : Fin N) : P := if i.val<t then a.A i else if i.val<2*t then a.B i else a.C i
def fam (i : Fin N) := Cells K (a.loc t i)
lemma rainbow : Rainbow (a.fam t) t := by
  constructor
  · intro i j k hi hj hj' hk
    simpa only [tri,fam,Cells,Set.mem_ofPred_eq,loc,if_pos hi,if_neg (not_lt.mpr hj),
      if_pos hj',if_neg (show ¬ k.val<t by omega),if_neg (not_lt.mpr hk)] using
      (show ∃ p : P, p-a.A i ∈ K ∧ p-a.B j ∈ K ∧ p-a.C k ∈ K from ⟨_,a.hits i j k⟩)
  · intro i j k l hi hj hj' hk p ha hb hc hl
    simp only [fam,Cells,Set.mem_ofPred_eq,loc,if_pos hi,if_neg (not_lt.mpr hj),
      if_pos hj',if_neg (show ¬ k.val<t by omega),if_neg (not_lt.mpr hk)] at ha hb hc hl
    split at hl
    · exact Or.inl (a.unique hl hb hc ha hb hc).1
    split at hl
    · exact Or.inr (Or.inl (a.unique ha hl hc ha hb hc).2.1)
    · exact Or.inr (Or.inr (a.unique ha hb hl ha hb hc).2.2)
lemma loc_inj : Function.Injective (a.loc t) := by
  have ea : Function.Injective a.A := by
    intro i j h
    obtain ⟨e,f,g⟩ := a.hits i i i
    exact (a.unique e f g (by rw [← h]; exact e) f g (i':=j)).1
  have eb : Function.Injective a.B := by
    intro i j h
    obtain ⟨e,f,g⟩ := a.hits i i i
    exact (a.unique e f g e (by rw [← h]; exact f) g (j':=j)).2.1
  have ec : Function.Injective a.C := by
    intro i j h
    obtain ⟨e,f,g⟩ := a.hits i i i
    exact (a.unique e f g e f (by rw [← h]; exact g) (k':=j)).2.2
  have ay (i : Fin N) : (a.A i).2.1 = 0 := rfl
  have by' (i : Fin N) : 1 ≤ (a.B i).2.1 ∧ (a.B i).2.1 ≤ 4 := by
    simp only [B]; constructor <;> linarith [a.ub i i,a.sb i]
  have cy (i : Fin N) : 5 ≤ (a.C i).2.1 := by
    simp only [C]; nlinarith [a.sb i,a.sp i]
  intro i j h
  have y := congrArg (fun p : P => p.2.1) h
  simp only [loc] at h y
  split_ifs at h y <;> first | exact ea h | exact eb h | exact ec h | linarith [ay i,ay j,by' i,by' j,cy i,cy j]
