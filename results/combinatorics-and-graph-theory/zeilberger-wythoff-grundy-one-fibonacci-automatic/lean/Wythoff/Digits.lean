import Std
import Wythoff.Table

namespace Wythoff

/-- Finite universal check. -/
def every (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => p n && every p n

theorem checked {p : Nat → Bool} {n : Nat} (h : every p n = true) {i : Nat} (hi : i < n) :
    p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [every, Bool.and_eq_true] at h
    by_cases e : i = n
    · exact e ▸ h.1
    · exact ih h.2 (by omega)

def go (q b : Nat) := (row q >>> (8*b)) % 256
def width (q : Nat) := if go q 1 == 255 then 1 else 2
def eps (q : Nat) := (row q >>> 16) % 2
def plusA (q : Nat) := (row q >>> 17) % 4
def plusD (q : Nat) := (row q >>> 19) % 8

abbrev RowOK (q : Nat) : Prop := (
  1 ≤ width q ∧ width q ≤ 2 ∧ eps q ≤ 1 ∧ plusA q ≤ 3 ∧ plusD q ≤ 6 ∧
  1 ≤ plusA q + plusD q + (1-eps q) ∧ plusA q + plusD q + (1-eps q) ≤ 9 ∧
  go q 0 < 165 ∧ width (go q 0) = 2 ∧
  eps (go q 0) = (if q = 164 then 0 else 1 - eps q) ∧
  (q ≠ 164 → go q 0 ≠ 164) ∧
  (1 < width q → go q 1 < 164 ∧ width (go q 1) = 1 ∧ eps (go q 1) = 1))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem rows_ok : every (fun q => decide (RowOK q)) 165 = true := by decide +kernel

theorem row_ok {q : Nat} (hq : q < 165) : RowOK q :=
  of_decide_eq_true (checked rows_ok hq)

theorem step_ok {q b : Nat} (h : q < 165) (hb : b < width q) :
    b ≤ 1 ∧ go q b < 165 ∧ width (go q b) + b = 2 := by
  obtain ⟨_,hw,_,_,_,_,_,h0,w0,_,_,h1⟩ := row_ok h
  have : b = 0 ∨ b = 1 := by omega
  rcases this with rfl | rfl
  · exact ⟨by decide, h0, w0⟩
  · obtain ⟨a,c,_⟩ := h1 hb
    exact ⟨by decide, by omega, by omega⟩

/-- A valid prefix has value n, shifted value s and final table state q.
Appending b to the right shifts all the old digits. -/
inductive Path : Nat → Nat → Nat → Prop where
  | root : Path 0 0 164
  | step {n s q b} : Path n s q → b < width q →
      Path (s+b) (s+n+2*b) (go q b)

namespace Path
variable {n s q m t r : Nat}

theorem bound (h : Path n s q) : q < 165 := by
  induction h with
  | root => decide
  | step _ hb ih => exact (step_ok ih hb).2.1

theorem zero_or_pos (h : Path n s q) :
    n = 0 ∧ s = 0 ∧ q = 164 ∨ 0 < n ∧ n < s ∧ q ≠ 164 := by
  induction h with
  | root => exact .inl ⟨rfl,rfl,rfl⟩
  | @step n s q b h hb ih =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,h0,h1⟩ := row_ok h.bound
    rcases ih with ⟨rfl,rfl,rfl⟩ | ⟨_,_,hq⟩
    · have : b = 0 ∨ b = 1 := by have := (step_ok h.bound hb).1; omega
      rcases this with rfl | rfl <;> decide
    · by_cases e : b = 0
      · subst b; exact .inr ⟨by omega, by omega, h0 hq⟩
      · have : b = 1 := by have := (step_ok h.bound hb).1; omega
        subst b
        have := (h1 hb).1
        exact .inr ⟨by omega, by omega, by omega⟩

/-- Children of consecutive indices form consecutive, disjoint blocks.
This gives uniqueness even with arbitrarily many padding zeros. -/
theorem compare (h : Path n s q) (g : Path m t r) :
    n < m ∧ s + width q ≤ t ∨ n = m ∧ s = t ∧ q = r ∨
    m < n ∧ t + width r ≤ s := by
  induction h generalizing m t r with
  | root =>
    rcases g.zero_or_pos with ⟨rfl,rfl,rfl⟩ | ⟨_,_,_⟩
    · exact .inr (.inl ⟨rfl,rfl,rfl⟩)
    · have : width 164 = 2 := by decide
      exact .inl ⟨by omega, by omega⟩
  | @step n s q b h hb ih =>
    have wb := (step_ok h.bound hb).2.2
    cases g with
    | root =>
      rcases (h.step hb).zero_or_pos with ⟨a,c,d⟩ | ⟨_,_,_⟩
      · exact .inr (.inl ⟨a,c,d⟩)
      · have : width 164 = 2 := by decide
        exact .inr (.inr ⟨by omega, by omega⟩)
    | @step m t r a g ha =>
      have wa := (step_ok g.bound ha).2.2
      rcases ih g with ⟨_,_⟩ | ⟨rfl,rfl,rfl⟩ | ⟨_,_⟩
      · exact .inl ⟨by omega, by omega⟩
      · by_cases e : a = b
        · subst a; exact .inr (.inl ⟨rfl,rfl,rfl⟩)
        · omega
      · exact .inr (.inr ⟨by omega, by omega⟩)

theorem unique (h : Path n s q) (g : Path n t r) : s = t ∧ q = r := by
  rcases h.compare g with ⟨_,_⟩ | ⟨_,a,b⟩ | ⟨_,_⟩
  · omega
  · exact ⟨a,b⟩
  · omega

theorem next (h : Path n s q) : ∃ r, Path (n+1) (s + width q) r := by
  induction h with
  | root => exact ⟨_, Path.root.step (b := 1) (by decide)⟩
  | @step n s q b h hb ih =>
    have wb := (step_ok h.bound hb).2.2
    by_cases hn : b+1 < width q
    · have hw := (row_ok h.bound).2.1
      have e : s+n+2*b+width (go q b) = s+n+2*(b+1) := by omega
      rw [e, Nat.add_assoc s b 1]
      exact ⟨_, h.step hn⟩
    · obtain ⟨r,g⟩ := ih
      have e : s+n+2*b+width (go q b) = s+width q+(n+1)+2*0 := by omega
      have f : s+b+1 = s+width q+0 := by omega
      rw [e, f]
      exact ⟨_, g.step (row_ok g.bound).1⟩

end Path

theorem total (n : Nat) : ∃ s q, Path n s q := by
  induction n with
  | zero => exact ⟨_,_,.root⟩
  | succ n ih =>
    obtain ⟨s,q,h⟩ := ih
    exact ⟨_,h.next⟩

noncomputable section
def S (n : Nat) := (total n).choose
def Q (n : Nat) := (total n).choose_spec.choose
theorem path (n : Nat) : Path n (S n) (Q n) := (total n).choose_spec.choose_spec
theorem q_lt (n : Nat) : Q n < 165 := (path n).bound

theorem S_step (n : Nat) : S (n+1) = S n + width (Q n) := by
  obtain ⟨_,h⟩ := (path n).next
  exact ((path _).unique h).1

theorem S_gap (n : Nat) : S n + 1 ≤ S (n+1) ∧ S (n+1) ≤ S n + 2 := by
  rw [S_step]
  obtain ⟨h,g,_⟩ := row_ok (q_lt n)
  omega

theorem child (n b : Nat) (h : b < width (Q n)) :
    S (S n+b) = S n+n+2*b ∧ Q (S n+b) = go (Q n) b :=
  (path _).unique ((path n).step h)

theorem S_S (n : Nat) : S (S n) = S n+n := (child n 0 (row_ok (q_lt n)).1).1
theorem S_zero : S 0 = 0 := ((path 0).unique .root).1
theorem Q_zero : Q 0 = 164 := ((path 0).unique .root).2
end
end Wythoff
