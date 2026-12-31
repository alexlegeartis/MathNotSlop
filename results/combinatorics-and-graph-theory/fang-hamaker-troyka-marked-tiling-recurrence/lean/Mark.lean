import Append

namespace FHT
noncomputable section

abbrev GapShape (n : ℕ) := Σ w : Shape n, Fin (w.1.length + 1)
abbrev MarkShape (n : ℕ) := Σ w : Shape n, Pos w.1 false

theorem dom_insert_mono (w : List Bool) (i : ℕ) (hi : i ≤ w.length) :
    dom (w.insertIdx i false) = dom w := by
  simpa [dom] using (List.perm_insertIdx false w hi).count_eq true

theorem weight_insert_mono (w : List Bool) (i : ℕ) (hi : i ≤ w.length) :
    weight (w.insertIdx i false) = weight w + 1 := by
  simp [weight, List.length_insertIdx_of_le_length hi, dom_insert_mono w i hi]
  omega

theorem dom_erase_mono (w : List Bool) (i : Fin w.length) (h : w.get i = false) :
    dom (w.eraseIdx i.val) = dom w := by
  have hi : i.val ≤ (w.eraseIdx i.val).length := by
    have := List.length_eraseIdx_add_one i.isLt
    omega
  have he := List.insertIdx_eraseIdx_getElem i.isLt
  change (w.eraseIdx i.val).insertIdx i.val (w.get i) = w at he
  rw [h] at he
  rw [← dom_insert_mono _ _ hi, he]

theorem weight_erase_mono (w : List Bool) (i : Fin w.length) (h : w.get i = false) :
    weight (w.eraseIdx i.val) + 1 = weight w := by
  have := List.length_eraseIdx_add_one i.isLt
  simp only [weight, dom_erase_mono w i h]
  omega

/-- A gap has an actual tile index, including the end gap. Inserting a monomer
at that position and marking the new monomer. -/
def insertMark {n : ℕ} (g : GapShape n) : MarkShape (n+1) :=
  let w := g.1.1
  let i := g.2.val
  have hi : i ≤ w.length := Nat.le_of_lt_succ g.2.isLt
  let v : Shape (n+1) := ⟨w.insertIdx i false, by rw [weight_insert_mono _ _ hi, g.1.2]⟩
  let j : Fin v.1.length := ⟨i, by
    change i < (w.insertIdx i false).length
    rw [List.length_insertIdx_of_le_length hi]
    omega⟩
  ⟨v, ⟨j, List.get_insertIdx_self w false i hi⟩⟩

/-- Delete precisely the marked monomer, retaining its original index as a gap. -/
def eraseMark {n : ℕ} (m : MarkShape (n+1)) : GapShape n :=
  let w := m.1.1
  let i := m.2.1
  let v : Shape n := ⟨w.eraseIdx i.val, by
    have h := weight_erase_mono w i m.2.2
    have hw : weight w = n+1 := m.1.2
    omega⟩
  ⟨v, ⟨i.val, by
    have h : (w.eraseIdx i.val).length + 1 = w.length := List.length_eraseIdx_add_one i.isLt
    change i.val < (w.eraseIdx i.val).length + 1
    rw [h]
    exact i.isLt⟩⟩

theorem gapShape_ext {n : ℕ} {x y : GapShape n}
    (h : x.1.1 = y.1.1) (hi : x.2.val = y.2.val) : x = y := by
  rcases x with ⟨⟨w, hw⟩, i⟩
  rcases y with ⟨⟨v, hv⟩, j⟩
  dsimp at h
  subst v
  have e : i = j := Fin.ext hi
  subst j
  rfl

theorem markShape_ext {n : ℕ} {x y : MarkShape n}
    (h : x.1.1 = y.1.1) (hi : x.2.1.val = y.2.1.val) : x = y := by
  rcases x with ⟨⟨w, hw⟩, ⟨i, hiw⟩⟩
  rcases y with ⟨⟨v, hv⟩, ⟨j, hjv⟩⟩
  dsimp at h
  subst v
  have e : i = j := Fin.ext hi
  subst j
  rfl

theorem erase_insertMark {n : ℕ} (g : GapShape n) : eraseMark (insertMark g) = g := by
  apply gapShape_ext
  · change (g.1.1.insertIdx g.2.val false).eraseIdx g.2.val = g.1.1
    exact List.eraseIdx_insertIdx_self false
  · rfl

theorem insert_eraseMark {n : ℕ} (m : MarkShape (n+1)) : insertMark (eraseMark m) = m := by
  apply markShape_ext
  · change (m.1.1.eraseIdx m.2.1.val).insertIdx m.2.1.val false = m.1.1
    have h := List.insertIdx_eraseIdx_getElem m.2.1.isLt
    change (m.1.1.eraseIdx m.2.1.val).insertIdx m.2.1.val (m.1.1.get m.2.1) = m.1.1 at h
    simpa only [m.2.2] using h
  · rfl

def markShapeEquiv (n : ℕ) : GapShape n ≃ MarkShape (n+1) :=
  ⟨insertMark, eraseMark, erase_insertMark, insert_eraseMark⟩

def gapSigma (n : ℕ) : Gap n ≃ Σ g : GapShape n, Labels g.1.1 where
  toFun g := ⟨⟨g.1.1,g.2⟩,g.1.2⟩
  invFun g := ⟨⟨g.1.1,g.2⟩,g.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def markSigma (n : ℕ) : Marked n ≃ Σ m : MarkShape n, Labels m.1.1 where
  toFun g := ⟨⟨g.1.1,g.2⟩,g.1.2⟩
  invFun g := ⟨⟨g.1.1,g.2⟩,g.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The bijection between a labelled tiling with a gap and a labelled tiling
with one more cell and a distinguished monomer; the old labels are unchanged
in their original relative order, since no domino was inserted. -/
def markEquiv (n : ℕ) : Gap n ≃ Marked (n+1) :=
  (gapSigma n).trans ((Equiv.sigmaCongr (markShapeEquiv n) (fun g =>
    Equiv.cast (by
      change Labels g.1.1 = Labels (g.1.1.insertIdx g.2.val false)
      rw [Labels, Labels, dom_insert_mono _ _ (by have := g.2.isLt; omega)]))).trans
      (markSigma (n+1)).symm)

end
end FHT
