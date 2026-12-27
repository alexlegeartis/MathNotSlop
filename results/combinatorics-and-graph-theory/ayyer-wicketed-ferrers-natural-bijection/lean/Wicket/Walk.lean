import Std

/-!
One matching algorithm for the two alphabets in the proof. Unmatched letters
determine the least possible starting and ending heights simultaneously.
-/
namespace Wicket

abbrev Word := List Bool
abbrev Pair := Bool × Bool

inductive Move where
  | rise | fall | flat
  deriving DecidableEq

class Steps (α : Type) where
  up : α
  dn : α
  read : α → Move
  read_up : read up = .rise
  read_dn : read dn = .fall
  is_up : ∀ x, read x = .rise → x = up
  is_dn : ∀ x, read x = .fall → x = dn

open Steps

instance : Steps Bool where
  up := true
  dn := false
  read b := if b then .rise else .fall
  read_up := rfl
  read_dn := rfl
  is_up := by decide
  is_dn := by decide

instance : Steps Pair where
  up := (true, false)
  dn := (false, true)
  read
    | (true, false) => .rise
    | (false, true) => .fall
    | _ => .flat
  read_up := rfl
  read_dn := rfl
  is_up := by rintro ⟨_|_, _|_⟩ <;> decide
  is_dn := by rintro ⟨_|_, _|_⟩ <;> decide

variable {α : Type} [Steps α]

def δ (x : α) : Int :=
  match read x with
  | .rise => 1
  | .fall => -1
  | .flat => 0

@[simp] theorem δ_up : δ (up : α) = 1 := by simp [δ, read_up]
@[simp] theorem δ_dn : δ (dn : α) = -1 := by simp [δ, read_dn]

/-- The heights at *all* vertices, including the endpoints, must be nonnegative. -/
def Runs (a : Int) : List α → Int → Prop
  | [], b => 0 ≤ a ∧ a = b
  | x :: w, b => 0 ≤ a ∧ Runs (a + δ x) w b

theorem runs_append (a b : Int) (w t : List α) :
    Runs a (w ++ t) b ↔ ∃ c, Runs a w c ∧ Runs c t b := by
  induction w generalizing a with
  | nil =>
    simp [Runs]
    constructor
    · intro h
      refine ⟨a, ⟨?_, rfl⟩, h⟩
      cases t <;> rw [Runs] at h <;> exact h.1
    · rintro ⟨_, ⟨_, rfl⟩, h⟩; exact h
  | cons x w ih =>
    simp only [List.cons_append, Runs, ih]
    constructor
    · rintro ⟨h, c, u, v⟩
      exact ⟨c, ⟨h, u⟩, v⟩
    · rintro ⟨c, ⟨h, u⟩, v⟩
      exact ⟨h, c, u, v⟩

theorem Runs.lift {a b : Int} {w : List α} (h : Runs a w b) {n : Int} (hn : 0 ≤ n) :
    Runs (a+n) w (b+n) := by
  induction w generalizing a with
  | nil => simp only [Runs] at *; omega
  | cons x w ih =>
    simp only [Runs] at *
    rw [show a + n + δ x = a + δ x + n by omega]
    exact ⟨by omega, ih h.2⟩

abbrev Exc (α : Type) [Steps α] := {w : List α // Runs 0 w 0}
abbrev Dyck := Exc Bool
abbrev Motzkin := Exc Pair

def emptyExc : Exc α := ⟨[], by simp [Runs]⟩

def concat (e f : Exc α) : Exc α :=
  ⟨e.val ++ f.val, (runs_append ..).mpr ⟨0, e.property, f.property⟩⟩

def wrap (e : Exc α) : Exc α :=
  ⟨up :: (e.val ++ [dn]), by
    rw [Runs, δ_up]
    exact ⟨by decide, (runs_append ..).mpr
      ⟨0+1, e.property.lift (by decide), by simp [Runs]⟩⟩⟩

structure Parts (α : Type) [Steps α] where
  left : List (Exc α)
  center : Exc α
  right : List (Exc α)

def downs (l : List (Exc α)) := l.flatMap fun e => e.val ++ [dn]
def ups (r : List (Exc α)) := r.flatMap fun e => up :: e.val

def join (p : Parts α) : List α := downs p.left ++ p.center.val ++ ups p.right

def prepend (e : Exc α) : Parts α → Parts α
  | ⟨[], c, r⟩ => ⟨[], concat e c, r⟩
  | ⟨f :: l, c, r⟩ => ⟨concat e f :: l, c, r⟩

@[simp] theorem prepend_lengths (e : Exc α) (p : Parts α) :
    (prepend e p).left.length = p.left.length ∧ (prepend e p).right = p.right := by
  rcases p with ⟨_|⟨_, _⟩, _, _⟩ <;> exact ⟨rfl, rfl⟩

@[simp] theorem prepend_empty (p : Parts α) : prepend emptyExc p = p := by
  rcases p with ⟨_|⟨_, _⟩, _, _⟩ <;> rfl

def rise : Parts α → Parts α
  | ⟨[], c, r⟩ => ⟨[], emptyExc, c :: r⟩
  | ⟨e :: l, c, r⟩ => prepend (wrap e) ⟨l, c, r⟩

def fall (p : Parts α) : Parts α := {p with left := emptyExc :: p.left}

def step (x : α) (p : Parts α) : Parts α :=
  match h : read x with
  | .rise => rise p
  | .fall => fall p
  | .flat => prepend ⟨[x], by simp [Runs, δ, h]⟩ p

def split : List α → Parts α
  | [] => ⟨[], emptyExc, []⟩
  | x :: w => step x (split w)

@[simp] theorem step_up (p : Parts α) : step up p = rise p := by
  unfold step; split <;> first | rfl | rename_i h; rw [read_up] at h; contradiction
@[simp] theorem step_dn (p : Parts α) : step dn p = fall p := by
  unfold step; split <;> first | rfl | rename_i h; rw [read_dn] at h; contradiction

@[simp] theorem join_prepend (e : Exc α) (p : Parts α) :
    join (prepend e p) = e.val ++ join p := by
  rcases p with ⟨_|⟨_, _⟩, _, _⟩ <;> simp [prepend, concat, join, downs]

theorem join_step (x : α) (p : Parts α) : join (step x p) = x :: join p := by
  unfold step
  split
  · rename_i hx
    rw [is_up x hx]
    rcases p with ⟨_|⟨_, _⟩, _, _⟩ <;> rw [rise]
    · simp [join, downs, ups, emptyExc]
    · rw [join_prepend]
      simp [join, downs, wrap]
  · rename_i hx
    rw [is_dn x hx]
    simp [join, fall, downs, emptyExc]
  · rw [join_prepend]; rfl

@[simp] theorem join_split (w : List α) : join (split w) = w := by
  induction w with
  | nil => rfl
  | cons x w ih => rw [split, join_step, ih]

/-- The free parameter is the minimum height. -/
def Fits (a : Int) (p : Parts α) (b : Int) : Prop :=
  ∃ m : Nat, a = m + (p.left.length : Int) ∧ b = m + (p.right.length : Int)

theorem fits_step (a b : Int) (x : α) (p : Parts α) :
    Fits a (step x p) b ↔ 0 ≤ a ∧ Fits (a + δ x) p b := by
  unfold step
  split
  · rename_i hx
    rcases p with ⟨_|⟨_, _⟩, _, _⟩ <;>
      simp [Fits, δ, hx, rise, (prepend_lengths _ _).1]
    · constructor
      · rintro ⟨m, _, _⟩
        exact ⟨by omega, m+1, by omega, by omega⟩
      · rintro ⟨_, m, _, _⟩
        exact ⟨m-1, by omega, by omega⟩
    · constructor
      · rintro ⟨m, _, _⟩
        exact ⟨by omega, m, by omega, by omega⟩
      · rintro ⟨_, m, _, _⟩
        exact ⟨m, by omega, by omega⟩
  · rename_i hx
    simp [Fits, δ, hx, fall]
    constructor
    · rintro ⟨m, _, _⟩
      exact ⟨by omega, m, by omega, by omega⟩
    · rintro ⟨_, m, _, _⟩
      exact ⟨m, by omega, by omega⟩
  · rename_i hx
    simp [Fits, δ, hx, (prepend_lengths _ _).1]
    intros; omega

theorem runs_split (a b : Int) (w : List α) : Runs a w b ↔ Fits a (split w) b := by
  induction w generalizing a with
  | nil =>
    simp [Runs, Fits, split]
    constructor
    · rintro ⟨_, _⟩
      exact ⟨a.toNat, by omega, by omega⟩
    · rintro ⟨m, _, _⟩
      omega
  | cons x w ih => rw [Runs, split, fits_step, ih]

/- When the first word has no unmatched rises, it simply prepends
its unmatched falls and its final excursion to the next word. -/
private def plug (p q : Parts α) : Parts α :=
  let t := prepend p.center q
  {t with left := p.left ++ t.left}

private theorem plug_prepend (e : Exc α) (p q : Parts α) :
    plug (prepend e p) q = prepend e (plug p q) := by
  rcases p with ⟨_|⟨_, _⟩, _, _⟩ <;> rcases q with ⟨_|⟨_, _⟩, _, _⟩ <;>
    simp [plug, prepend, concat]

private theorem plug_step (x : α) (p q : Parts α) (h : (step x p).right = []) :
    p.right = [] ∧ step x (plug p q) = plug (step x p) q := by
  unfold step at *
  split at h
  · rcases p with ⟨_|⟨f, l⟩, c, r⟩
    · simp [rise] at h
    · rw [rise, (prepend_lengths _ _).2] at h
      refine ⟨h, ?_⟩
      rw [rise, plug_prepend]
      rfl
  · exact ⟨h, rfl⟩
  · rw [(prepend_lengths _ _).2] at h
    exact ⟨h, (plug_prepend ..).symm⟩

private theorem split_plug (w t : List α) (h : (split w).right = []) :
    split (w ++ t) = plug (split w) (split t) := by
  induction w with
  | nil => simp [split, plug]
  | cons x w ih =>
    rw [split] at h
    have s := plug_step x (split w) (split t) h
    rw [List.cons_append, split, split, ih s.1, s.2]

theorem split_exc (e : Exc α) : split e.val = ⟨[], e, []⟩ := by
  have h := (runs_split ..).mp e.property
  have u := join_split e.val
  cases s : split e.val with
  | mk l c r =>
    rw [s] at h u
    simp [Fits] at h
    obtain ⟨_, hl, hr⟩ := h
    have : l = [] := List.length_eq_zero_iff.mp (by omega)
    have : r = [] := List.length_eq_zero_iff.mp (by omega)
    subst l r
    have : c = e := Subtype.ext (by simpa [join, downs, ups] using u)
    rw [this]

theorem split_prepend (e : Exc α) (t : List α) :
    split (e.val ++ t) = prepend e (split t) := by
  rw [split_plug e.val t (by rw [split_exc]), split_exc]
  rfl

theorem split_ups (r : List (Exc α)) : split (ups r) = ⟨[], emptyExc, r⟩ := by
  induction r with
  | nil => rfl
  | cons e r ih =>
    change split (up :: (e.val ++ ups r)) = _
    rw [split, step_up, split_prepend, ih]
    simp [prepend, concat, rise, emptyExc]

@[simp] theorem split_join (p : Parts α) : split (join p) = p := by
  rcases p with ⟨l, c, r⟩
  induction l with
  | nil =>
    change split (c.val ++ ups r) = _
    rw [split_prepend, split_ups]
    simp [prepend, concat, emptyExc]
  | cons e l ih =>
    rw [show join ⟨e::l, c, r⟩ = e.val ++ dn :: join ⟨l, c, r⟩ by simp [join, downs]]
    rw [split_prepend, split, step_dn, ih]
    simp [prepend, fall, concat, emptyExc]

theorem runs_join (a b : Int) (p : Parts α) : Runs a (join p) b ↔ Fits a p b := by
  rw [runs_split, split_join]

end Wicket
