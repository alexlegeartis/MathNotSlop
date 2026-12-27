import Wicket.Layout

/-! Peel at east steps. Applying the same operation to the reversed
and interchanged suffix implements the right-hand side. -/
namespace Wicket

def east (w : Word) := w.count true
def north (w : Word) := w.count false

@[simp] theorem east_nil : east [] = 0 := rfl
@[simp] theorem north_nil : north [] = 0 := rfl
@[simp] theorem east_cons (x : Bool) (w : Word) :
    east (x::w) = east w + x.toNat := by cases x <;> simp [east]
@[simp] theorem north_cons (x : Bool) (w : Word) :
    north (x::w) = north w + (!x).toNat := by cases x <;> simp [north]
@[simp] theorem east_append (w t : Word) : east (w ++ t) = east w + east t := List.count_append
@[simp] theorem north_append (w t : Word) : north (w ++ t) = north w + north t :=
  List.count_append

theorem coordinates (w : Word) : east w + north w = w.length := by
  induction w with
  | nil => rfl
  | cons x w ih => cases x <;> simp <;> omega

theorem bits (b : Bool) : b.toNat + (!b).toNat = 1 := by cases b <;> rfl

def dual (w : Word) := (w.map Bool.not).reverse

@[simp] theorem dual_dual (w : Word) : dual (dual w) = w := by
  simp [dual, Function.comp_def]
@[simp] theorem dual_length (w : Word) : (dual w).length = w.length := by simp [dual]
@[simp] theorem east_dual (w : Word) : east (dual w) = north w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [show dual (x::w) = dual w ++ [!x] by simp [dual]]
    simp [ih]
@[simp] theorem north_dual (w : Word) : north (dual w) = east w := by
  rw [← east_dual, dual_dual]

def block (k : Nat) (w : Word) : Word := List.replicate k false ++ true :: w

def peel : Word → Nat × Word
  | [] => (0, [])
  | true :: w => (0, w)
  | false :: w => ((peel w).1 + 1, (peel w).2)

@[simp] theorem peel_block (k : Nat) (w : Word) : peel (block k w) = (k, w) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show block (k+1) w = false :: block k w by simp [block, List.replicate_succ]]
    simp [peel, ih]

theorem block_peel (w : Word) (h : 0 < east w) : block (peel w).1 (peel w).2 = w := by
  induction w with
  | nil => simp at h
  | cons x w ih =>
    cases x
    · simp at h
      rw [peel, show block ((peel w).1+1) (peel w).2 =
        false :: block (peel w).1 (peel w).2 by simp [block, List.replicate_succ], ih h]
    · rfl

@[simp] theorem east_block (k : Nat) (w : Word) : east (block k w) = east w + 1 := by
  simp [block, east, List.count_replicate]

@[simp] theorem block_length (k : Nat) (w : Word) :
    (block k w).length = k+1+w.length := by simp [block]; omega

theorem east_peel (w : Word) (h : 0 < east w) : east w = east (peel w).2 + 1 := by
  have t := congrArg east (block_peel w h)
  rw [east_block] at t
  exact t.symm

def flag : Nat → Bool
  | 0 => false
  | _+1 => true

def extra : Nat → Word → Word
  | 0, w => w
  | v+1, w => block v w

def edge : List Nat → Nat → Nat → Word → Word
  | [], u, v, w => block u (extra v w)
  | p::l, u, v, w => block p (edge l u v w)

def Side.edge (s : Side) := Wicket.edge s.packets s.u s.v s.free

def unpack : Nat → Bool → Word → Side
  | 0, false, w => ⟨[], (peel w).1, 0, (peel w).2⟩
  | 0, true, w =>
    let p := peel (peel w).2
    ⟨[], (peel w).1, p.1+1, p.2⟩
  | a+1, f, w =>
    let s := unpack a f (peel w).2
    {s with packets := (peel w).1 :: s.packets}

@[simp] theorem unpack_count (a : Nat) (f : Bool) (w : Word) :
    (unpack a f w).packets.length = a ∧ flag (unpack a f w).v = f := by
  induction a generalizing w with
  | zero => cases f <;> exact ⟨rfl, rfl⟩
  | succ a ih => simp [unpack, (ih _).1, (ih _).2]

@[simp] theorem unpack_edge (s : Side) :
    unpack s.packets.length (flag s.v) s.edge = s := by
  rcases s with ⟨l, u, v, w⟩
  induction l with
  | nil => cases v <;> simp [Side.edge, edge, unpack, flag, extra]
  | cons p l ih =>
    simp only [Side.edge, List.length_cons, edge, unpack, peel_block] at *
    rw [ih]

theorem edge_unpack (a : Nat) (f : Bool) (w : Word)
    (h : a + 1 + f.toNat ≤ east w) : (unpack a f w).edge = w := by
  have h₁ : 0 < east w := by omega
  have h₂ := east_peel w h₁
  induction a generalizing w with
  | zero =>
    cases f
    · exact block_peel w h₁
    · simp only [unpack, Side.edge, edge, extra]
      rw [block_peel _ (by simp at h; omega), block_peel w h₁]
  | succ a ih =>
    have h₃ : 0 < east (peel w).2 := by omega
    have t := ih (peel w).2 (by omega) h₃ (east_peel _ h₃)
    change block (peel w).1 (unpack a f (peel w).2).edge = _
    rw [t, block_peel w h₁]

theorem edge_east (s : Side) :
    east s.edge = s.packets.length + 1 + (flag s.v).toNat + east s.free := by
  rcases s with ⟨l, u, v, w⟩
  induction l with
  | nil => cases v <;> simp [Side.edge, edge, flag, extra] <;> omega
  | cons p l ih =>
    simp only [Side.edge, edge, east_block, List.length_cons] at *
    omega

theorem edge_length (s : Side) : s.edge.length = s.size + 1 := by
  rcases s with ⟨l, u, v, w⟩
  induction l with
  | nil => cases v <;> simp [Side.edge, Side.size, edge, cost, extra] <;> omega
  | cons p l ih =>
    simp only [Side.edge, Side.size, edge, block_length, cost_cons] at *
    omega

end Wicket
