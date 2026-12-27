import Wicket.Rows

/-! Discrete diagonal test for containment. No interpolation or topological
assumption is used. Compare a point (x, y) to the (x+1)-st east step, which
must precede the y-th north step. -/
namespace Wicket

theorem row_lower (w : Word) (a j : Nat) (hj : j < north w) :
    a ≤ atRow (widths a w) j := by
  induction w generalizing a j with
  | nil => simp at hj
  | cons b w ih =>
    cases b
    · cases j with
      | zero => exact Nat.le_refl _
      | succ j => exact ih a j (by simp at hj; omega)
    · have h := ih (a+1) j (by simpa using hj)
      rw [widths]; omega

theorem diagonal (w : Word) (a x y : Nat) (hy : 0 < y) (ht : y ≤ north w) :
    x < east (w.take (x+y)) ↔ a+x < atRow (widths a w) (y-1) := by
  induction w generalizing a x y with
  | nil => simp at ht; omega
  | cons b w ih =>
    cases y with
    | zero => contradiction
    | succ j =>
      cases b
      · simp at ht
        cases j with
        | zero =>
          have h : east (w.take x) ≤ x := by
            have := coordinates (w.take x)
            simp only [List.length_take] at this
            omega
          simp [widths, atRow]; omega
        | succ j =>
          have h := ih a x (j+1) (by omega) ht
          simpa [widths, atRow, Nat.add_assoc] using h
      · simp at ht
        cases x with
        | zero =>
          have h := row_lower w (a+1) j (by omega)
          simp [widths]; omega
        | succ x =>
          have h := ih (a+1) x (j+1) (by omega) ht
          rw [show x.succ+j.succ = (x+(j+1))+1 by omega]
          simp only [List.take_succ_cons, east_cons, Bool.toNat_true, widths, Nat.succ_sub_one] at *
          omega

theorem row_prefix (w : Word) (a j : Nat) (hj : j < north w) :
    ∃ k, k < w.length ∧ north (w.take k) = j ∧
      a + east (w.take k) = atRow (widths a w) j := by
  induction w generalizing a j with
  | nil => simp at hj
  | cons b w ih =>
    cases b
    · cases j with
      | zero => exact ⟨0, by simp, rfl, rfl⟩
      | succ j =>
        obtain ⟨k, hk, hy, hx⟩ := ih a j (by simp at hj; omega)
        exact ⟨k+1, by simp [hk], by simp [hy], by simpa [atRow, widths] using hx⟩
    · obtain ⟨k, hk, hy, hx⟩ := ih (a+1) j (by simpa using hj)
      refine ⟨k+1, by simp [hk], by simp [hy], ?_⟩
      simp [widths]; omega

theorem prefix_row (v : Word) (a k : Nat) (hk : k ≤ v.length) :
    north (v.take k) < north (v ++ [false]) ∧
    a + east (v.take k) ≤ atRow (widths a (v ++ [false])) (north (v.take k)) := by
  induction v generalizing a k with
  | nil =>
    have : k = 0 := by simp at hk; omega
    subst k
    exact ⟨by decide, Nat.le_refl _⟩
  | cons b v ih =>
    cases k with
    | zero =>
      have h : 0 < north (b :: v ++ [false]) := by simp; omega
      exact ⟨h, row_lower _ _ _ h⟩
    | succ k =>
      simp at hk
      cases b
      · simpa [atRow, widths] using ih a k hk
      · obtain ⟨hy, hx⟩ := ih (a+1) k hk
        simp [widths]
        constructor <;> simp at * <;> omega

def Gap (o i : Word) (A B : Nat) : Prop :=
  ∀ k, k ≤ i.length → A + east (i.take k) < east (o.take (A+B+k))

def Room (o i : Word) (A B : Nat) : Prop :=
  ∀ j, j < north i → A + atRow (widths 0 i) j < atRow (widths 0 o) (B+j-1)

theorem gap_room (o v : Word) (A B : Nat) (bottom : 0 < B)
    (top : B + north (v ++ [false]) < north o) :
    Gap o (v ++ [false]) A B ↔ Room o (v ++ [false]) A B := by
  constructor
  · intro hg j hj
    obtain ⟨k, hk, hy, hx⟩ := row_prefix _ 0 _ hj
    have hc := coordinates ((v ++ [false]).take k)
    rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hk)] at hc
    have t := hg k (Nat.le_of_lt hk)
    rw [show A+B+k = (A+east ((v ++ [false]).take k))+(B+j) by omega,
      diagonal _ 0 _ _ (by omega) (by omega)] at t
    omega
  · intro hr
    have aux : ∀ k, k ≤ v.length →
        A + east (v.take k) < east (o.take (A+B+k)) := by
      intro k hk
      obtain ⟨hy, hx⟩ := prefix_row v 0 k hk
      have h := hr _ hy
      have hc := coordinates (v.take k)
      rw [List.length_take, Nat.min_eq_left hk] at hc
      rw [show A+B+k = (A+east (v.take k))+(B+north (v.take k)) by omega,
        diagonal _ 0 _ _ (by omega) (by omega)]
      omega
    intro k hk
    by_cases hv : k ≤ v.length
    · rw [List.take_append_of_le_length hv]
      exact aux k hv
    · have h := aux _ (Nat.le_refl _)
      rw [List.take_length] at h
      have he : k = v.length + 1 := by simp at hk; omega
      rw [List.take_of_length_le (by simp; omega), he, ← Nat.add_assoc, List.take_add_one]
      simp only [east_append, east_cons, east_nil, Bool.toNat_false]
      omega

theorem gap_length (o i : Word) (A B : Nat) (h : Gap o i A B)
    (top : B+north i < north o) : A+B+i.length+2 ≤ o.length := by
  have t := h i.length (Nat.le_refl _)
  rw [List.take_length] at t
  have e := congrArg east (List.take_append_drop (A+B+i.length) o)
  rw [east_append] at e
  have := coordinates o
  have := coordinates i
  omega

structure Placement where
  o : Word
  i : Word
  A : Nat
  B : Nat
  left : 0 < A
  bottom : 0 < B
  top : B + north (border i) < north (border o)
  gap : Gap (border o) (border i) A B

theorem border_room (o i : Word) (A B : Nat) (hb : 0 < B)
    (ht : B + north (border i) < north (border o)) :
    Gap (border o) (border i) A B ↔ Room (border o) (border i) A B :=
  gap_room (border o) (true :: i) A B hb ht

def Placement.toRows (x : Placement) : Wicketed where
  outer := diagram x.o
  inner := diagram x.i
  A := x.A
  B := x.B
  left := x.left
  bottom := x.bottom
  top := by simpa only [height_diagram] using x.top
  room := by
    rw [height_diagram]
    exact (border_room _ _ _ _ x.bottom x.top).mp x.gap

def Wicketed.toBoundary (d : Wicketed) : Placement where
  o := d.outer.word
  i := d.inner.word
  A := d.A
  B := d.B
  left := d.left
  bottom := d.bottom
  top := by rw [← height_diagram, ← height_diagram, diagram_word, diagram_word]; exact d.top
  gap := by
    apply (border_room _ _ _ _ d.bottom _).mpr
    · unfold Room
      rw [← height_diagram]
      change ∀ j, j < (diagram d.inner.word).height →
        d.A + atRow (diagram d.inner.word).rows j < atRow (diagram d.outer.word).rows (d.B+j-1)
      rw [diagram_word, diagram_word]
      exact d.room
    · rw [← height_diagram, ← height_diagram, diagram_word, diagram_word]; exact d.top

@[simp] theorem boundary_rows (x : Placement) : x.toRows.toBoundary = x := by
  simp [Placement.toRows, Wicketed.toBoundary]

@[simp] theorem rows_boundary (d : Wicketed) : d.toBoundary.toRows = d := by
  simp [Placement.toRows, Wicketed.toBoundary]

end Wicket
