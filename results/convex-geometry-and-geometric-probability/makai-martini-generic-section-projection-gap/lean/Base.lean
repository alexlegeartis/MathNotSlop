import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic
open scoped BigOperators
open Set
namespace MM
abbrev V (d : ℕ) := Fin d → ℝ
def dot {d : ℕ} (x y : V d) : ℝ := ∑ j, x j * y j
lemma dot_comm {d} (x y : V d) : dot x y = dot y x := by
  simp only [dot, mul_comm]
lemma dot_add_left {d} (x y z : V d) : dot (x+y) z = dot x z + dot y z := by
  simp [dot, add_mul, Finset.sum_add_distrib]
lemma dot_smul_left {d} (a : ℝ) (x y : V d) : dot (a • x) y = a * dot x y := by
  simp [dot, Finset.mul_sum, mul_assoc]
lemma dot_add_right {d} (x y z : V d) : dot x (y+z) = dot x y + dot x z := by
  rw [dot_comm, dot_add_left, dot_comm y, dot_comm z]
lemma dot_smul_right {d} (a : ℝ) (x y : V d) : dot x (a • y) = a * dot x y := by
  rw [dot_comm, dot_smul_left, dot_comm y]
lemma dot_self_nonneg {d} (x : V d) : 0 ≤ dot x x :=
  Finset.sum_nonneg fun j _ => mul_self_nonneg (x j)
lemma dot_self_pos {d} {x : V d} (hx : x ≠ 0) : 0 < dot x x := by
  obtain ⟨j,hj⟩ : ∃ j, x j ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  apply lt_of_lt_of_le (mul_self_pos.mpr hj)
  exact Finset.single_le_sum (f := fun i => x i*x i)
    (fun i _ => mul_self_nonneg _) (Finset.mem_univ j)
lemma dot_neg_left {d} (x y : V d) : dot (-x) y = -dot x y := by
  simp [dot, neg_mul, Finset.sum_neg_distrib]
lemma dot_sub_left {d} (x y z : V d) : dot (x-y) z = dot x z - dot y z := by
  simp [dot, sub_mul, Finset.sum_sub_distrib]
lemma dot_sub_right {d} (x y z : V d) : dot x (y-z) = dot x y - dot x z := by
  rw [dot_comm, dot_sub_left, dot_comm y, dot_comm z]
lemma continuous_dot {d} : Continuous (fun p : V d × V d => dot p.1 p.2) := by
  unfold dot
  fun_prop
def unit {d} (u : V d) : Prop := dot u u = 1
def onFrame {d k} (f : Fin k → V d) : Prop :=
  ∀ i j, dot (f i) (f j) = if i=j then 1 else 0
def project {d k} (f : Fin k → V d) (x : V d) : V k := fun i => dot (f i) x
lemma continuous_project {d k} : Continuous (fun p : (Fin k → V d) × V d => project p.1 p.2) := by
  unfold project dot
  fun_prop
def body {d} (K : Set (V d)) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty
def symmetric {d} (K : Set (V d)) : Prop := ∀ x, x ∈ K ↔ -x ∈ K
def cut {d} (K : Set (V d)) (η : V d) (b : ℝ) : Set (V d) :=
  {y | y ∈ K ∧ dot η y = b}
def Equality {d k} (K : Set (V d)) (f : Fin k → V d) (η : V d) (b : ℝ) : Prop :=
  project f '' cut K η b = project f '' K
def Bad {d k : ℕ} (K : Set (V d)) : Prop :=
  ∃ (f : Fin k → V d) (η : V d) (b : ℝ), onFrame f ∧ unit η ∧ Equality K f η b
def supportAt {d} (K : Set (V d)) (u x : V d) : Prop :=
  x ∈ K ∧ ∀ y ∈ K, dot u y ≤ dot u x
def uniqueSupport {d} (K : Set (V d)) (u x : V d) : Prop :=
  supportAt K u x ∧ ∀ y, supportAt K u y → y=x
lemma support_in_cut {d k} {K : Set (V d)} {f : Fin k → V d}
    {η x : V d} {b : ℝ} {a c : ℝ} {i j : Fin k}
    (hs : uniqueSupport K (a • f i + c • f j) x)
    (he : Equality K f η b) : dot η x = b := by
  have hx : project f x ∈ project f '' K := ⟨x,hs.1.1,rfl⟩
  rw [← he] at hx
  obtain ⟨y,hy,hproj⟩ := hx
  have h1 := congrFun hproj i
  have h2 := congrFun hproj j
  change dot (f i) y = dot (f i) x at h1
  change dot (f j) y = dot (f j) x at h2
  have hv : dot (a • f i + c • f j) y = dot (a • f i + c • f j) x := by
    simp only [dot_add_left,dot_smul_left,h1,h2]
  have hys : supportAt K (a • f i + c • f j) y :=
    ⟨hy.1,fun z hz => hv ▸ hs.1.2 z hz⟩
  have hxy := hs.2 y hys
  exact hxy ▸ hy.2
end MM
