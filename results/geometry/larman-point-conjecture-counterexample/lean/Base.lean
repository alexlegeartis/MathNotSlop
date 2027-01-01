import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace Larman
noncomputable section
abbrev V := ℝ × ℝ × ℝ × ℝ

def dot (x y : V) : ℝ := x.1*y.1+x.2.1*y.2.1+x.2.2.1*y.2.2.1+x.2.2.2*y.2.2.2
def a (x : V) : ℝ := x.1^2+x.2.1^2
def b (x : V) : ℝ := x.2.2.1^2+x.2.2.2^2
def F (x : V) : ℝ := a x + b x + (a x)^2
def K : Set V := {x | F x ≤ 1}
def p : V := (1/8,1/8,1/8,1/8)
def q : V := (1/8,0,0,0)
def e₁ : V := (1,0,0,0)
def e₃ : V := (0,0,1,0)

lemma dot_comm (x y : V) : dot x y = dot y x := by unfold dot; ring
@[simp] lemma dot_zero_left (x : V) : dot 0 x = 0 := by simp [dot]
@[simp] lemma dot_zero_right (x : V) : dot x 0 = 0 := by simp [dot]
@[simp] lemma dot_add_left (x y z : V) : dot (x+y) z = dot x z + dot y z := by simp [dot]; ring
@[simp] lemma dot_add_right (x y z : V) : dot x (y+z) = dot x y + dot x z := by simp [dot]; ring
@[simp] lemma dot_sub_left (x y z : V) : dot (x-y) z = dot x z - dot y z := by simp [dot]; ring
@[simp] lemma dot_sub_right (x y z : V) : dot x (y-z) = dot x y - dot x z := by simp [dot]; ring
@[simp] lemma dot_neg_left (x y : V) : dot (-x) y = -dot x y := by simp [dot]; ring
@[simp] lemma dot_neg_right (x y : V) : dot x (-y) = -dot x y := by simp [dot]; ring
@[simp] lemma dot_smul_left (r : ℝ) (x y : V) : dot (r • x) y = r * dot x y := by simp [dot,smul_eq_mul]; ring
@[simp] lemma dot_smul_right (r : ℝ) (x y : V) : dot x (r • y) = r * dot x y := by simp [dot,smul_eq_mul]; ring

lemma a_nonneg (x : V) : 0 ≤ a x := by unfold a; positivity
lemma b_nonneg (x : V) : 0 ≤ b x := by unfold b; positivity
lemma dot_self (x : V) : dot x x = a x + b x := by unfold dot a b; ring
lemma dot_nonneg (x : V) : 0 ≤ dot x x := by rw [dot_self]; exact add_nonneg (a_nonneg x) (b_nonneg x)
lemma dot_pos {x : V} (h : x ≠ 0) : 0 < dot x x := by
  by_contra! hh
  have h1 : x.1 = 0 := by unfold dot at hh; nlinarith [sq_nonneg x.2.1,sq_nonneg x.2.2.1,sq_nonneg x.2.2.2]
  have h2 : x.2.1 = 0 := by unfold dot at hh; nlinarith [sq_nonneg x.1,sq_nonneg x.2.2.1,sq_nonneg x.2.2.2]
  have h3 : x.2.2.1 = 0 := by unfold dot at hh; nlinarith [sq_nonneg x.1,sq_nonneg x.2.1,sq_nonneg x.2.2.2]
  have h4 : x.2.2.2 = 0 := by unfold dot at hh; nlinarith [sq_nonneg x.1,sq_nonneg x.2.1,sq_nonneg x.2.2.1]
  apply h
  exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
lemma eq_zero_of_dot_zero {x : V} (h : dot x x = 0) : x = 0 := by
  by_contra hn
  linarith [dot_pos hn]
@[simp] lemma F_neg (x : V) : F (-x) = F x := by simp [F,a,b]
@[simp] lemma F_zero : F (0:V) = 0 := by norm_num [F,a,b]
lemma dot_bound {x : V} (hx : x ∈ K) : dot x x ≤ 1 := by
  change F x ≤ 1 at hx
  rw [dot_self]
  unfold F at hx
  nlinarith [sq_nonneg (a x)]

def refl (n : V) (k : ℝ) (x : V) : V := x-(2*(dot x n-k)) • n
def Mirror (S : Set V) (u : V) (c : ℝ) (n : V) (k : ℝ) : Prop :=
  dot n n = 1 ∧ dot n u = 0 ∧ ∀ x, dot x u = c → (x ∈ S ↔ refl n k x ∈ S)
def LarmanPoint (S : Set V) (x : V) : Prop :=
  x ∈ interior S ∧ ∀ u : V, u ≠ 0 → ∃ n k, Mirror S u (dot x u) n k
def RevolutionPoint (S : Set V) (x : V) : Prop :=
  x ∈ interior S ∧ ∀ u : V, u ≠ 0 → ∃ n, Mirror S u (dot x u) n (dot x n)
def radial (q u x : V) : V := x-(q+(dot (x-q) u) • u)
def BodyRev (S : Set V) : Prop :=
  ∃ q u : V, dot u u = 1 ∧ ∀ x y : V,
    dot (x-q) u = dot (y-q) u →
    dot (radial q u x) (radial q u x) = dot (radial q u y) (radial q u y) →
    (x ∈ S ↔ y ∈ S)
def Ellipsoid (S : Set V) : Prop :=
  ∃ c : V, ∃ Q : V → ℝ, Continuous Q ∧
    (∀ r : ℝ, ∀ x, Q (r • x) = r^2 * Q x) ∧
    (∀ x y, Q (x+y) + Q (x-y) = 2*Q x+2*Q y) ∧
    (∀ x, x ∈ S ↔ Q (x-c) ≤ 1)
lemma refl_plane {u n : V} (h : dot n u = 0) (k : ℝ) (x : V) :
    dot (refl n k x) u = dot x u := by simp [refl,h]
lemma refl_involutive {n : V} (h : dot n n = 1) (k : ℝ) :
    Function.Involutive (refl n k) := by
  intro x
  unfold refl
  rw [dot_sub_left,dot_smul_left,h]
  have h0 : 2 * (dot x n - 2 * (dot x n - k) * 1 - k) = -(2*(dot x n-k)) := by ring
  rw [h0,neg_smul,sub_neg_eq_add,sub_add_cancel]

lemma F_cont : Continuous F := by
  unfold F a b
  fun_prop
lemma strict_mem {x : V} (h : F x < 1) : x ∈ interior K := by
  apply mem_interior_iff_mem_nhds.mpr
  unfold K
  exact Filter.mem_of_superset ((isOpen_lt F_cont continuous_const).mem_nhds h) (by intro y hy; exact le_of_lt (show F y < 1 from hy))
lemma p_int : p ∈ interior K := strict_mem (by norm_num [p,F,a,b])
lemma q_int : q ∈ interior K := strict_mem (by norm_num [q,F,a,b])
lemma zero_mem : (0:V) ∈ K := by change F 0 ≤ 1; norm_num

end
end Larman
