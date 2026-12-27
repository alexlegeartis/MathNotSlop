import Wicket.Diagonal

/-! Synchronize the two boundaries and remove the two forced inner
letters. All subtractions of gaps take place in the integers. -/
namespace Wicket

def finish (a : Int) (w : List Pair) : Int :=
  a + east (w.map Prod.fst) - east (w.map Prod.snd)

theorem finish_cons (a : Int) (p : Pair) (w : List Pair) :
    finish a (p::w) = finish (a+δ p) w := by
  rcases p with ⟨_|_, _|_⟩ <;> simp [finish] <;> omega

theorem runs_finish (a b : Int) (w : List Pair) :
    Runs a w b ↔ (∀ k, k ≤ w.length → 0 ≤ finish a (w.take k)) ∧ finish a w = b := by
  induction w generalizing a with
  | nil => simp [Runs, finish]
  | cons p w ih =>
    rw [Runs, ih, finish_cons]
    constructor
    · rintro ⟨ha, h, hb⟩
      refine ⟨?_, hb⟩
      rintro (_|k) hk
      · simpa [finish] using ha
      · rw [List.take_succ_cons, finish_cons]
        exact h _ (by simpa using hk)
    · rintro ⟨h, hb⟩
      refine ⟨by simpa [finish] using h 0 (by omega), ?_, hb⟩
      intro k hk
      simpa only [List.take_succ_cons, finish_cons] using h (k+1) (by simp [hk])

theorem Runs.nonneg {a b : Int} {α : Type} [Steps α] {w : List α} (h : Runs a w b) :
    0 ≤ a ∧ 0 ≤ b := by
  induction w generalizing a with
  | nil => rw [Runs] at h; omega
  | cons _ _ ih => rw [Runs] at h; exact ⟨h.1, (ih h.2).2⟩

structure Frame where
  p : Word
  q : Word
  f : Bool
  z : Bool
  path : List Pair

namespace Frame

/-- The outer edge words omit their forced first and last letters.
The right edge is stored reversed with directions interchanged. -/
def outer (x : Frame) : Word :=
  x.p ++ ((!x.f) :: (x.path.map Prod.fst ++ (x.z :: dual x.q)))

def inner (x : Frame) : Word := x.path.map Prod.snd

def whole (x : Frame) : List Pair := (!x.f, true) :: (x.path ++ [(x.z, false)])

theorem inner_eq (x : Frame) : border x.inner = x.whole.map Prod.snd := by
  simp [inner, border, whole]

theorem outer_eq (x : Frame) : border x.outer =
    (true :: x.p) ++ (x.whole.map Prod.fst ++ (dual x.q ++ [false])) := by
  simp [outer, whole, border]

def start (x : Frame) (A : Nat) : Int := (east x.p : Int) - A - x.f.toNat
def stop (x : Frame) (A : Nat) : Int := finish (x.start A) x.path

theorem full_gap (x : Frame) (A B : Nat) (hs : A+B = x.p.length+1) :
    Gap (border x.outer) (border x.inner) A B ↔
      Runs ((east x.p : Int)-A) x.whole (finish ((east x.p : Int)-A) x.whole) := by
  rw [outer_eq, inner_eq, runs_finish, eq_self, and_true]
  unfold Gap
  rw [List.length_map]
  apply forall_congr'
  intro k
  apply imp_congr_right
  intro hk
  rw [hs, show x.p.length+1 = (true::x.p).length from rfl,
    List.take_length_add_append, List.take_append_of_le_length (by simpa using hk)]
  simp only [finish, List.map_take, east_append, east_cons, Bool.toNat_true]
  omega

theorem gap_iff (x : Frame) (A B : Nat) (hs : A+B = x.p.length+1) :
    Gap (border x.outer) (border x.inner) A B ↔ Runs (x.start A) x.path (x.stop A) := by
  have first : δ (!x.f, true) = -(x.f.toNat : Int) := by cases x.f <;> rfl
  have last : δ (x.z, false) = (x.z.toNat : Int) := by cases x.z <;> rfl
  rw [full_gap _ _ _ hs, whole, Runs, finish_cons, first,
      show (east x.p : Int)-A + -(x.f.toNat : Int) = x.start A by unfold start; omega,
      runs_append]
  have he : finish (x.start A) (x.path ++ [(x.z, false)]) = x.stop A + x.z.toNat := by
    simp [stop, finish]; omega
  rw [he]
  constructor
  · rintro ⟨_, c, hc, _⟩
    have eq : x.stop A = c := ((runs_finish ..).mp hc).2
    rw [eq]
    exact hc
  · intro h
    obtain ⟨ha, hb⟩ := h.nonneg
    refine ⟨by unfold start at ha; omega, x.stop A, h, ?_⟩
    rw [Runs, Runs, last]
    omega

theorem top_iff (x : Frame) (A B : Nat) (hs : A+B = x.p.length+1) :
    B + north (border x.inner) < north (border x.outer) ↔
      x.stop A + x.z.toNat < (east x.q : Int) := by
  have hp := coordinates x.p
  have hi := coordinates (x.path.map Prod.snd)
  have ho := coordinates (x.path.map Prod.fst)
  rw [List.length_map] at hi ho
  have := bits x.z
  simp [outer, inner, border, stop, start, finish]
  omega

/-- Chop at a specified prefix length. Default letters will never be used
on a valid placement, as proved by the reconstruction theorem below. -/
def chop (o i : Word) (n : Nat) : Frame :=
  let a := o.drop n
  let t := a.tail.drop i.length
  ⟨o.take n, dual t.tail, !(a.headD false), t.headD false,
    (a.tail.take i.length).zip i⟩

@[simp] theorem chop_frame (x : Frame) : chop x.outer x.inner x.p.length = x := by
  unfold chop outer inner
  rw [List.take_left, List.drop_left]
  simp only [List.tail_cons, List.headD_cons, Bool.not_not]
  rw [show (x.path.map Prod.snd).length = (x.path.map Prod.fst).length by simp,
    List.drop_left, List.take_left, zip_projections]
  simp

private theorem exists_frame (o i : Word) (n : Nat) (h : n+i.length+2 ≤ o.length) :
    ∃ x : Frame, x.outer = o ∧ x.inner = i ∧ x.p.length = n := by
  have hp : (o.take n).length = n := by rw [List.length_take]; omega
  have ha : i.length + 2 ≤ (o.drop n).length := by rw [List.length_drop]; omega
  have u := List.take_append_drop n o
  cases e : o.drop n with
  | nil => rw [e] at ha; simp at ha
  | cons b v =>
    rw [e] at u ha
    rw [List.length_cons] at ha
    have hv : (v.take i.length).length = i.length := by rw [List.length_take]; omega
    have hq : 0 < (v.drop i.length).length := by rw [List.length_drop]; omega
    have t := List.take_append_drop i.length v
    cases g : v.drop i.length with
    | nil => rw [g] at hq; contradiction
    | cons z q =>
      rw [g] at t
      refine ⟨⟨o.take n, dual q, !b, z, (v.take i.length).zip i⟩, ?_, ?_, hp⟩
      · simp only [outer, dual_dual, Bool.not_not, List.map_fst_zip (Nat.le_of_eq hv), t, u]
      · exact List.map_snd_zip (Nat.le_of_eq hv.symm)

theorem chop_spec (o i : Word) (n : Nat) (h : n+i.length+2 ≤ o.length) :
    (chop o i n).outer = o ∧ (chop o i n).inner = i ∧ (chop o i n).p.length = n := by
  obtain ⟨x, rfl, rfl, rfl⟩ := exists_frame o i n h
  rw [chop_frame]
  exact ⟨rfl, rfl, rfl⟩

end Frame
end Wicket
