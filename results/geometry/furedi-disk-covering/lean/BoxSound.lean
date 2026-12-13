import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Basic

namespace OSP.Furedi

abbrev Bound (n : Nat) := Fin n → ℤ
abbrev Point (n : Nat) := Fin n → ℝ

def InBox {n : Nat} (lo hi : Bound n) (x : Point n) : Prop :=
  ∀ i, (lo i : ℝ) ≤ x i ∧ x i ≤ (hi i : ℝ)

def After {n : Nat} (x : Point n) : Prop :=
  ∀ i j, i ≤ j → x j ≤ x i

theorem boxSplit {n : Nat} (lo hi : Bound n) (x : Point n)
    (k : Fin n) (m : ℤ) (hx : InBox lo hi x) :
    InBox lo (Function.update hi k m) x ∨
    InBox (Function.update lo k m) hi x := by
  by_cases h : x k ≤ (m : ℝ)
  · left
    intro i
    refine ⟨(hx i).1, ?_⟩
    by_cases e : i = k
    · subst i; simpa using h
    · simpa [Function.update_of_ne e] using (hx i).2
  · right
    intro i
    refine ⟨?_, (hx i).2⟩
    by_cases e : i = k
    · subst i; simpa using (le_of_lt (lt_of_not_ge h))
    · simpa [Function.update_of_ne e] using (hx i).1

def tightLo {n : Nat} (lo : Bound n) (i j : Fin n) : Bound n :=
  Function.update lo i (max (lo i) (lo j))

def tightHi {n : Nat} (hi : Bound n) (i j : Fin n) : Bound n :=
  Function.update hi j (min (hi j) (hi i))

theorem tightenLow {n : Nat} (lo hi : Bound n) (x : Point n) (i j : Fin n)
    (hij : i ≤ j) (hx : InBox lo hi x) (ho : After x) :
    InBox (tightLo lo i j) hi x := by
  intro k
  refine ⟨?_, (hx k).2⟩
  by_cases e : k = i
  · subst k
    have hh := le_trans (hx j).1 (ho i j hij)
    simpa [tightLo, Int.cast_max, max_le_iff] using And.intro (hx i).1 hh
  · simpa [tightLo, Function.update_of_ne e] using (hx k).1

theorem tightenHigh {n : Nat} (lo hi : Bound n) (x : Point n) (i j : Fin n)
    (hij : i ≤ j) (hx : InBox lo hi x) (ho : After x) :
    InBox lo (tightHi hi i j) x := by
  intro k
  refine ⟨(hx k).1, ?_⟩
  by_cases e : k = j
  · subst k
    have hh := le_trans (ho i j hij) (hx i).2
    simpa [tightHi, Int.cast_min, le_min_iff] using And.intro (hx j).2 hh
  · simpa [tightHi, Function.update_of_ne e] using (hx k).2

inductive Covered {n : Nat} (leaf : Bound n → Bound n → Prop) :
    Bound n → Bound n → Prop
  | empty {lo hi} (i : Fin n) (h : hi i < lo i) : Covered leaf lo hi
  | terminal {lo hi} (h : leaf lo hi) : Covered leaf lo hi
  | split {lo hi} (i : Fin n) (m : ℤ)
      (left : Covered leaf lo (Function.update hi i m))
      (right : Covered leaf (Function.update lo i m) hi) : Covered leaf lo hi
  | tightenL {lo hi} (i j : Fin n) (h : i ≤ j)
      (rest : Covered leaf (tightLo lo i j) hi) : Covered leaf lo hi
  | tightenU {lo hi} (i j : Fin n) (h : i ≤ j)
      (rest : Covered leaf lo (tightHi hi i j)) : Covered leaf lo hi

theorem Covered.sound {n : Nat} {leaf : Bound n → Bound n → Prop}
    {P : Point n → Prop}
    (valid : ∀ lo hi, leaf lo hi → ∀ x, InBox lo hi x → After x → P x)
    {lo hi} (certificate : Covered leaf lo hi) (x) (hx : InBox lo hi x) (ho : After x) :
    P x := by
  induction certificate with
  | empty i h =>
    exact False.elim ((not_lt_of_ge (le_trans (hx i).1 (hx i).2)) (Int.cast_lt.mpr h))
  | terminal h => exact valid _ _ h x hx ho
  | split i m _ _ il ir =>
    rcases boxSplit _ _ x i m hx with hl | hr
    · exact il hl
    · exact ir hr
  | tightenL i j h _ ih => exact ih (tightenLow _ _ x i j h hx ho)
  | tightenU i j h _ ih => exact ih (tightenHigh _ _ x i j h hx ho)

#print axioms Covered.sound

end OSP.Furedi
