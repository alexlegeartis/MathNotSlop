import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Algebraic part of the seven-point estimate. The fifteen entries are the
oriented areas [0ij], scaled so that the small-triangle threshold is 1.
A subsequence from 1 to 6 cuts out a fan of disjoint triangles (up to
their edges). Its total scaled area is at most 9.
-/
noncomputable section
namespace Soifer.Fan
variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

structure Data (F : Type) where
  d12 : F
  d13 : F
  d14 : F
  d15 : F
  d16 : F
  d23 : F
  d24 : F
  d25 : F
  d26 : F
  d34 : F
  d35 : F
  d36 : F
  d45 : F
  d46 : F
  d56 : F

structure Feasible (x : Data F) : Prop where
  p12 : 0 < x.d12 - 1
  p13 : 0 < x.d13 - 1
  p14 : 0 < x.d14 - 1
  p15 : 0 < x.d15 - 1
  p16 : 0 < x.d16 - 1
  p23 : 0 < x.d23 - 1
  p24 : 0 < x.d24 - 1
  p25 : 0 < x.d25 - 1
  p26 : 0 < x.d26 - 1
  p34 : 0 < x.d34 - 1
  p35 : 0 < x.d35 - 1
  p36 : 0 < x.d36 - 1
  p45 : 0 < x.d45 - 1
  p46 : 0 < x.d46 - 1
  p56 : 0 < x.d56 - 1
  a16 : 0 ≤ -x.d16 + 9
  a126 : 0 ≤ -x.d12 - x.d26 + 9
  a136 : 0 ≤ -x.d13 - x.d36 + 9
  a146 : 0 ≤ -x.d14 - x.d46 + 9
  a156 : 0 ≤ -x.d15 - x.d56 + 9
  a1236 : 0 ≤ -x.d12 - x.d23 - x.d36 + 9
  a1246 : 0 ≤ -x.d12 - x.d24 - x.d46 + 9
  a1256 : 0 ≤ -x.d12 - x.d25 - x.d56 + 9
  a1346 : 0 ≤ -x.d13 - x.d34 - x.d46 + 9
  a1356 : 0 ≤ -x.d13 - x.d35 - x.d56 + 9
  a1456 : 0 ≤ -x.d14 - x.d45 - x.d56 + 9
  a12346 : 0 ≤ -x.d12 - x.d23 - x.d34 - x.d46 + 9
  a12356 : 0 ≤ -x.d12 - x.d23 - x.d35 - x.d56 + 9
  a12456 : 0 ≤ -x.d12 - x.d24 - x.d45 - x.d56 + 9
  a13456 : 0 ≤ -x.d13 - x.d34 - x.d45 - x.d56 + 9
  a123456 : 0 ≤ -x.d12 - x.d23 - x.d34 - x.d45 - x.d56 + 9
  r1234 : x.d13 * x.d24 - x.d12 * x.d34 - x.d14 * x.d23 = 0
  r1235 : x.d13 * x.d25 - x.d12 * x.d35 - x.d15 * x.d23 = 0
  r1236 : x.d13 * x.d26 - x.d12 * x.d36 - x.d16 * x.d23 = 0
  r1245 : x.d14 * x.d25 - x.d12 * x.d45 - x.d15 * x.d24 = 0
  r1246 : x.d14 * x.d26 - x.d12 * x.d46 - x.d16 * x.d24 = 0
  r1256 : x.d15 * x.d26 - x.d12 * x.d56 - x.d16 * x.d25 = 0
  r1345 : x.d14 * x.d35 - x.d13 * x.d45 - x.d15 * x.d34 = 0
  r1346 : x.d14 * x.d36 - x.d13 * x.d46 - x.d16 * x.d34 = 0
  r1356 : x.d15 * x.d36 - x.d13 * x.d56 - x.d16 * x.d35 = 0
  r1456 : x.d15 * x.d46 - x.d14 * x.d56 - x.d16 * x.d45 = 0
  r2345 : x.d24 * x.d35 - x.d23 * x.d45 - x.d25 * x.d34 = 0
  r2346 : x.d24 * x.d36 - x.d23 * x.d46 - x.d26 * x.d34 = 0
  r2356 : x.d25 * x.d36 - x.d23 * x.d56 - x.d26 * x.d35 = 0
  r2456 : x.d25 * x.d46 - x.d24 * x.d56 - x.d26 * x.d45 = 0
  r3456 : x.d35 * x.d46 - x.d34 * x.d56 - x.d36 * x.d45 = 0
  s123 : 0 < x.d12 - x.d13 + x.d23 - 1 ∨ 0 < -x.d12 + x.d13 - x.d23 - 1
  s234 : 0 < x.d23 - x.d24 + x.d34 - 1 ∨ 0 < -x.d23 + x.d24 - x.d34 - 1
  s345 : 0 < x.d34 - x.d35 + x.d45 - 1 ∨ 0 < -x.d34 + x.d35 - x.d45 - 1
  s456 : 0 < x.d45 - x.d46 + x.d56 - 1 ∨ 0 < -x.d45 + x.d46 - x.d56 - 1
  s124 : 0 < x.d12 - x.d14 + x.d24 - 1 ∨ 0 < -x.d12 + x.d14 - x.d24 - 1
  s134 : 0 < x.d13 - x.d14 + x.d34 - 1 ∨ 0 < -x.d13 + x.d14 - x.d34 - 1
  s235 : 0 < x.d23 - x.d25 + x.d35 - 1 ∨ 0 < -x.d23 + x.d25 - x.d35 - 1
  s245 : 0 < x.d24 - x.d25 + x.d45 - 1 ∨ 0 < -x.d24 + x.d25 - x.d45 - 1
  s346 : 0 < x.d34 - x.d36 + x.d46 - 1 ∨ 0 < -x.d34 + x.d36 - x.d46 - 1
  s356 : 0 < x.d35 - x.d36 + x.d56 - 1 ∨ 0 < -x.d35 + x.d36 - x.d56 - 1
  s125 : 0 < x.d12 - x.d15 + x.d25 - 1 ∨ 0 < -x.d12 + x.d15 - x.d25 - 1
  s135 : 0 < x.d13 - x.d15 + x.d35 - 1 ∨ 0 < -x.d13 + x.d15 - x.d35 - 1
  s145 : 0 < x.d14 - x.d15 + x.d45 - 1 ∨ 0 < -x.d14 + x.d15 - x.d45 - 1
  s236 : 0 < x.d23 - x.d26 + x.d36 - 1 ∨ 0 < -x.d23 + x.d26 - x.d36 - 1
  s246 : 0 < x.d24 - x.d26 + x.d46 - 1 ∨ 0 < -x.d24 + x.d26 - x.d46 - 1
  s256 : 0 < x.d25 - x.d26 + x.d56 - 1 ∨ 0 < -x.d25 + x.d26 - x.d56 - 1
  s126 : 0 < x.d12 - x.d16 + x.d26 - 1 ∨ 0 < -x.d12 + x.d16 - x.d26 - 1
  s136 : 0 < x.d13 - x.d16 + x.d36 - 1 ∨ 0 < -x.d13 + x.d16 - x.d36 - 1
  s146 : 0 < x.d14 - x.d16 + x.d46 - 1 ∨ 0 < -x.d14 + x.d16 - x.d46 - 1
  s156 : 0 < x.d15 - x.d16 + x.d56 - 1 ∨ 0 < -x.d15 + x.d16 - x.d56 - 1

/- Proof constructors for the integer certificates. Every leaf adds
one or more strictly positive terms to nonnegative products and multiples
of the Plücker relations. The resulting polynomial is zero by ring
normalization, contradicting positivity. -/
theorem unitPos (_ : Data F) : (0 : F) < 1 := zero_lt_one
theorem plus {a b : F} (h : 0 < a) (k : 0 ≤ b) : 0 < a + b :=
  add_pos_of_pos_of_nonneg h k
theorem pp {a b : F} (n : ℕ) (h : 0 < a) (k : 0 < b) :
    0 < (n + 1 : F) * a * b :=
  mul_pos (mul_pos (by positivity) h) k
theorem nn {a b : F} (n : ℕ) (h : 0 ≤ a) (k : 0 ≤ b) :
    0 ≤ (n : F) * a * b := mul_nonneg (mul_nonneg (by positivity) h) k
omit [IsStrictOrderedRing F] in
theorem zz {a : F} (n : ℤ) (h : a = 0) : 0 ≤ (n : F) * a := by simp [h]
omit [IsStrictOrderedRing F] in
theorem reject {a : F} (h : 0 < a) (e : a = 0) : False := h.ne' e

end Soifer.Fan
