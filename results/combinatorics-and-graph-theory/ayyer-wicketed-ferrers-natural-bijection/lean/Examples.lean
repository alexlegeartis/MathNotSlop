import Wicket

/-! Kernel reductions of the public maps on the two examples in the note. -/
open Wicket

def single : Ferrers := ⟨[1], by decide, by simp [Increasing]⟩

def smallest : Wicketed where
  outer := ⟨[3, 3, 3], by decide, by simp [Increasing]⟩
  inner := single
  A := 1
  B := 1
  left := by decide
  bottom := by decide
  top := by decide
  room := by
    intro j hj
    change j < 1 at hj
    have : j = 0 := by omega
    subst j; decide

example : forward smallest = (single, single, single, single, emptyExc) := by rfl
example : inverse (single, single, single, single, emptyExc) = smallest := by rfl
example : smallest.half = 8 := by rfl

def worked : Wicketed where
  outer := ⟨[1, 2, 4, 4, 5, 5, 5, 5], by decide, by simp [Increasing]⟩
  inner := ⟨[2, 2, 2], by decide, by simp [Increasing]⟩
  A := 1
  B := 4
  left := by decide
  bottom := by decide
  top := by decide
  room := by
    intro j hj
    change j < 3 at hj
    have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases this with rfl|rfl|rfl <;> decide

def workedTarget : Target :=
  (single, single, ⟨[1, 1], by decide, by simp [Increasing]⟩,
    ⟨[1, 2, 2, 4, 4], by decide, by simp [Increasing]⟩,
    ⟨[true, false], by simp [Runs]⟩)

example : forward worked = workedTarget := by rfl
example : inverse workedTarget = worked := by rfl
example : worked.half = 18 := by rfl
example : weight workedTarget = 18 := by rfl

#eval (worked.half, (forward worked).2.2.2.1.rows, (forward worked).2.2.2.2.val)
#eval ((inverse workedTarget).outer.rows, (inverse workedTarget).inner.rows,
       (inverse workedTarget).A, (inverse workedTarget).B)

/- Here the minimum is one and both optional runs occur. The gap is
3, 2, 3 and the two free words of interest are UD and DU. -/
def raised : Wicketed where
  outer := ⟨[4, 5, 5, 5, 5], by decide, by simp [Increasing]⟩
  inner := single
  A := 1
  B := 3
  left := by decide
  bottom := by decide
  top := by decide
  room := by
    intro j hj
    change j < 1 at hj
    have : j = 0 := by omega
    subst j; decide

def raisedTarget : Target :=
  (single, single, ⟨[2, 2], by decide, by simp [Increasing]⟩,
    ⟨[1, 2], by decide, by simp [Increasing]⟩, emptyExc)

example : forward raised = raisedTarget := by rfl
example : inverse raisedTarget = raised := by rfl

/- This placement would fit cellwise but the bottom right corner
of the puncture touches the outer boundary. -/
example (d : Wicketed) (o : d.outer.rows = [2, 3, 3]) (i : d.inner.rows = [1])
    (x : d.A = 1) (y : d.B = 1) : False := by
  have h := d.room 0 (by simp [Ferrers.height, i])
  rw [o, i, x, y] at h
  exact (by decide : ¬ (1 + atRow [1] 0 < atRow [2, 3, 3] (1+0-1))) h
