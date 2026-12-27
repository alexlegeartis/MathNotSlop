import Wicket.Edges

/-! Ferrers diagrams in Ayyer's row convention. Rows are indexed from zero
at the bottom. The word and row descriptions are proved interchangeable. -/
namespace Wicket

/-- Weak increase from a lower bound, applied initially with lower bound one. -/
def Increasing (a : Nat) : List Nat → Prop
  | [] => True
  | b :: r => a ≤ b ∧ Increasing b r

structure Ferrers where
  rows : List Nat
  nonempty : rows ≠ []
  increasing : Increasing 1 rows

def atRow (l : List Nat) (j : Nat) := l[j]?.getD 0

def Ferrers.height (d : Ferrers) := d.rows.length
def Ferrers.width (d : Ferrers) := d.rows.getLast?.getD 0
def Ferrers.half (d : Ferrers) := d.width + d.height

/-- The bottom right corner of each row of the hole must be strictly
inside the row just *below* it, in addition to left, bottom and top clearance. -/
structure Wicketed where
  outer : Ferrers
  inner : Ferrers
  A : Nat
  B : Nat
  left : 0 < A
  bottom : 0 < B
  top : B + inner.height < outer.height
  room : ∀ j, j < inner.height →
    A + atRow inner.rows j < atRow outer.rows (B+j-1)

def Wicketed.half (d : Wicketed) := d.outer.half + d.inner.half

def border (w : Word) : Word := true :: (w ++ [false])

def widths (a : Nat) : Word → List Nat
  | [] => []
  | true :: w => widths (a+1) w
  | false :: w => a :: widths a w

def trace (a : Nat) : List Nat → Word
  | [] => []
  | b :: r => List.replicate (b-a) true ++ false :: trace b r

theorem widths_increasing (w : Word) (a b : Nat) (h : a ≤ b) :
    Increasing a (widths b w) := by
  induction w generalizing a b with
  | nil => trivial
  | cons x w ih =>
    cases x
    · exact ⟨h, ih _ _ (Nat.le_refl _)⟩
    · exact ih _ (b+1) (by omega)

@[simp] theorem widths_length (a : Nat) (w : Word) : (widths a w).length = north w := by
  induction w generalizing a with
  | nil => rfl
  | cons x w ih => cases x <;> simp [widths, ih]

theorem widths_last (a : Nat) (w : Word) :
    (widths a (w ++ [false])).getLast? = some (a + east w) := by
  induction w generalizing a with
  | nil => rfl
  | cons x w ih =>
    cases x
    · change ([a] ++ widths a (w ++ [false])).getLast? = _
      rw [List.getLast?_append, ih]
      simp
    · rw [List.cons_append, widths, ih]
      simp [Nat.add_assoc, Nat.add_comm]

theorem widths_repeat (a k : Nat) (w : Word) :
    widths a (List.replicate k true ++ w) = widths (a+k) w := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, widths, ih, show a+1+k = a+k.succ by omega]

theorem widths_trace (a : Nat) (r : List Nat) (h : Increasing a r) :
    widths a (trace a r) = r := by
  induction r generalizing a with
  | nil => rfl
  | cons b r ih =>
    rw [Increasing] at h
    rw [trace, widths_repeat, Nat.add_sub_of_le h.1, widths, ih _ h.2]

theorem trace_last (a : Nat) (r : List Nat) (h : r ≠ []) :
    trace a r = (trace a r).dropLast ++ [false] := by
  induction r generalizing a with
  | nil => contradiction
  | cons b r ih =>
    cases r with
    | nil => simp [trace]
    | cons c t =>
      rw [trace]
      generalize hv : trace b (c::t) = v
      have e := ih b (by simp)
      rw [hv] at e
      rw [e, ← List.cons_append, ← List.append_assoc, List.dropLast_append_cons]
      simp

/-- Moving one east step from the initial run into the initial width. -/
theorem trace_step (a : Nat) (r : List Nat) (h : Increasing (a+1) r) (hn : r ≠ []) :
    trace a r = true :: trace (a+1) r := by
  cases r with
  | nil => contradiction
  | cons b r =>
    rw [Increasing] at h
    rw [trace, trace, show b-a = b-(a+1)+1 by omega, List.replicate_succ, List.cons_append]

theorem trace_widths (a : Nat) (w : Word) :
    trace a (widths a (w ++ [false])) = w ++ [false] := by
  induction w generalizing a with
  | nil => simp [trace, widths]
  | cons x w ih =>
    cases x
    · simp [widths, trace, ih]
    · rw [List.cons_append, widths, trace_step a _ (widths_increasing _ _ _ (Nat.le_refl _)),
        ih]
      intro he
      have := congrArg List.length he
      simp at this

def diagram (w : Word) : Ferrers where
  rows := widths 0 (border w)
  nonempty := by
    intro h
    have := congrArg List.length h
    simp [border] at this
  increasing := widths_increasing (w ++ [false]) 1 1 (Nat.le_refl _)

def Ferrers.word (d : Ferrers) := (trace 1 d.rows).dropLast

@[simp] theorem diagram_word (d : Ferrers) : diagram d.word = d := by
  have h := widths_trace _ _ d.increasing
  rw [trace_last _ _ d.nonempty] at h
  cases d
  simp only [diagram, Ferrers.word, border, widths] at *
  exact congrArg_of_rows h
where
  congrArg_of_rows {u v : Ferrers} (h : u.rows = v.rows) : u = v := by
    cases u; cases v; congr

@[simp] theorem word_diagram (w : Word) : (diagram w).word = w := by
  simp [Ferrers.word, diagram, border, widths, trace_widths]

@[simp] theorem height_diagram (w : Word) : (diagram w).height = north (border w) :=
  widths_length ..

@[simp] theorem width_diagram (w : Word) : (diagram w).width = east (border w) := by
  change (widths 0 ((true :: w) ++ [false])).getLast?.getD 0 = _
  rw [widths_last]
  simp [border]

@[simp] theorem half_diagram (w : Word) : (diagram w).half = (border w).length := by
  rw [Ferrers.half, width_diagram, height_diagram, coordinates]

end Wicket
