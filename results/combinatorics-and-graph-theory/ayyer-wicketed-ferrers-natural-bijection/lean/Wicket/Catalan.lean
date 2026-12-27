import Wicket.Walk

/-! Doubled steps and the first return of the central excursion. -/
namespace Wicket

/-- The second bit records an inner north step. End with the closing down step. -/
def pairs : List Pair → Word
  | [] => [false]
  | (x, y) :: w => x :: (!y) :: pairs w

def unpairs : Word → List Pair
  | x :: y :: t => (x, !y) :: unpairs t
  | _ => []

@[simp] theorem unpairs_pairs (w : List Pair) : unpairs (pairs w) = w := by
  induction w with
  | nil => rfl
  | cons p _ ih => cases p; simp [pairs, unpairs, ih]

@[simp] theorem pairs_length (w : List Pair) : (pairs w).length = 2*w.length+1 := by
  induction w with
  | nil => rfl
  | cons p _ ih => cases p; simp [pairs, ih]; omega

@[simp] theorem δ_true : δ true = 1 := rfl
@[simp] theorem δ_false : δ false = -1 := rfl
@[simp] theorem δ_EE : δ (true, true) = 0 := rfl
@[simp] theorem δ_EN : δ (true, false) = 1 := rfl
@[simp] theorem δ_NE : δ (false, true) = -1 := rfl
@[simp] theorem δ_NN : δ (false, false) = 0 := rfl

@[simp] theorem bool_up : (Steps.up : Bool) = true := rfl
@[simp] theorem bool_dn : (Steps.dn : Bool) = false := rfl

theorem runs_pair (x y : Bool) (w : Word) (a : Int) :
    Runs (2*a+1) (x :: y :: w) 0 ↔
      0 ≤ a ∧ Runs (2*(a+δ (x, !y))+1) w 0 := by
  cases x <;> cases y <;> simp only [Runs, δ_true, δ_false, Bool.not_true,
    Bool.not_false, δ_EE, δ_EN, δ_NE, δ_NN] <;>
    refine ⟨fun ⟨_, _, h⟩ => ⟨by omega, ?_⟩, fun ⟨_, h⟩ => ⟨by omega, by omega, ?_⟩⟩ <;>
    exact (congrArg (fun i => Runs i w 0) (show _ = _ by omega)).mp h

theorem runs_pairs (w : List Pair) (a : Int) :
    Runs (2*a+1) (pairs w) 0 ↔ Runs a w 0 := by
  induction w generalizing a with
  | nil => simp [Runs, pairs]; omega
  | cons p w ih =>
    rcases p with ⟨x, y⟩
    rw [pairs, runs_pair, Bool.not_not, ih, Runs]

theorem pairs_unpairs (w : Word) (a : Int) (h : Runs (2*a+1) w 0) :
    pairs (unpairs w) = w := by
  match w with
  | [] => simp [Runs] at h; omega
  | [false] => rfl
  | [true] => simp [Runs] at h; omega
  | x :: y :: t =>
    rw [unpairs, pairs, Bool.not_not, pairs_unpairs t (a+δ (x, !y)) ((runs_pair ..).mp h).2]

def phi (e : Motzkin) : Dyck :=
  ⟨true :: pairs e.val, by rw [Runs]; exact ⟨by decide, (runs_pairs _ 0).mpr e.property⟩⟩

def decoration : Option Motzkin → Dyck
  | none => emptyExc
  | some e => phi e

def unmark : Dyck → Option Motzkin
  | ⟨[], _⟩ => none
  | ⟨false :: t, h⟩ => by
    have bad := h
    rw [Runs, δ_false] at bad
    cases t <;> simp [Runs] at bad
  | ⟨true :: t, h⟩ => some ⟨unpairs t, by
    have ht : Runs (2*0+1) t 0 := (show 0 ≤ (0:Int) ∧ Runs 1 t 0 from h).2
    rw [← runs_pairs _ 0, pairs_unpairs _ _ ht]
    exact ht⟩

@[simp] theorem unmark_phi (e : Motzkin) : unmark (phi e) = some e := by
  simp [phi, unmark]

@[simp] theorem unmark_decoration (o : Option Motzkin) :
    unmark (decoration o) = o := by
  cases o with
  | none => rfl
  | some e => exact unmark_phi e

@[simp] theorem decoration_unmark (d : Dyck) : decoration (unmark d) = d := by
  rcases d with ⟨_|⟨_|_, t⟩, h⟩
  · rfl
  · rw [Runs, δ_false] at h; cases t <;> simp [Runs] at h
  · apply Subtype.ext
    change true :: pairs (unpairs t) = true :: t
    rw [pairs_unpairs _ 0 (show Runs 1 t 0 from (show 0 ≤ (0:Int) ∧ Runs 1 t 0 from h).2)]

@[simp] theorem phi_length (e : Motzkin) : (phi e).val.length = 2*e.val.length+2 := by
  simp [phi, Nat.add_assoc]

/-- In the tail of a nonempty Dyck word exactly one down letter is unmatched. -/
def fork (e : Motzkin) : Dyck × Dyck :=
  let p := split (pairs e.val)
  (p.left.headD emptyExc, p.center)

theorem fork_parts (e : Motzkin) :
    split (pairs e.val) = ⟨[(fork e).1], (fork e).2, []⟩ := by
  have h := (runs_split ..).mp ((runs_pairs _ 0).mpr e.property)
  unfold fork
  cases s : split (pairs e.val) with
  | mk l c r =>
    rw [s] at h
    obtain ⟨m, hl, hr⟩ := h
    change 0 = (m:Int) + r.length at hr
    change 2*0+1 = (m:Int) + l.length at hl
    have : r = [] := List.length_eq_zero_iff.mp (by omega)
    subst r
    have hh : l.length = 1 := by omega
    match l with
    | [] => contradiction
    | [_] => rfl
    | _::_::_ => simp at hh

def fuse (c d : Dyck) : Motzkin := (unmark (concat (wrap c) d)).getD emptyExc

theorem phi_fuse (c d : Dyck) : phi (fuse c d) = concat (wrap c) d := by
  have h := decoration_unmark (concat (wrap c) d)
  unfold fuse
  cases s : unmark (concat (wrap c) d) with
  | none =>
    rw [s] at h
    have bad := congrArg Subtype.val h
    simp [decoration, emptyExc, concat, wrap] at bad
  | some e => rw [s] at h; exact h

@[simp] theorem fork_fuse (c d : Dyck) : fork (fuse c d) = (c, d) := by
  have h : pairs (fuse c d).val = join ⟨[c], d, []⟩ := by
    have v := congrArg Subtype.val (phi_fuse c d)
    simpa [phi, concat, wrap, join, downs, ups]
      using v
  unfold fork
  rw [h, split_join]
  rfl

@[simp] theorem fuse_fork (e : Motzkin) : fuse (fork e).1 (fork e).2 = e := by
  have h := join_split (pairs e.val)
  rw [fork_parts] at h
  have g : concat (wrap (fork e).1) (fork e).2 = phi e := by
    apply Subtype.ext
    simp [concat, wrap, phi]
    simpa [join, downs, ups] using h
  rw [fuse, g, unmark_phi]
  rfl

theorem fuse_length (c d : Dyck) : 2*(fuse c d).val.length = c.val.length + d.val.length := by
  have h := congrArg (fun e : Dyck => e.val.length) (phi_fuse c d)
  simp only [phi_length, concat, wrap, List.length_append, List.length_cons, List.length_nil] at h
  omega

end Wicket
