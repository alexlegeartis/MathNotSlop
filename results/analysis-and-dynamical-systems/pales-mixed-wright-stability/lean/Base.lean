import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


noncomputable section
namespace MixedWright
open Set

/-- All functions may be extended arbitrarily off their stated domains. -/
def WrightBound (I : Set ℝ) (f : ℝ → ℝ) (B : ℝ) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    f ((1-t)*x+t*y) + f (t*x+(1-t)*y) ≤ f x + f y + B

def Mixed (I : Set ℝ) (f : ℝ → ℝ) (δ ε : ℝ) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    f ((1-t)*x+t*y) + f (t*x+(1-t)*y) ≤
      f x + f y + 4*δ + 4*ε*t*(1-t)*|x-y|

def OneSided (I : Set ℝ) (f : ℝ → ℝ) (D E : ℝ) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    f ((1-t)*x+t*y) ≤ (1-t)*f x + t*f y + D + E*t*(1-t)*|x-y|

/-- Boundedness on every closed interval with both endpoints in I. -/
def SegmentBounded (I : Set ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ a ∈ I, ∀ b ∈ I, a ≤ b → ∃ C : ℝ, ∀ x ∈ Icc a b, |u x| ≤ C

def Decomposition (I : Set ℝ) (f : ℝ → ℝ) (δ ε : ℝ) : Prop :=
  ∃ (A : ℝ →+ ℝ) (g h l : ℝ → ℝ), ConvexOn ℝ I g ∧
    (∀ x ∈ I, |h x| ≤ 2*δ) ∧
    (∀ x ∈ I, ∀ y ∈ I, |l x-l y| ≤ 4*ε*|x-y|) ∧
    (∀ x ∈ I, f x = A x+g x+h x+l x)

/-- Mrowiec 2003, DOI 10.1007/s000100300010.
The uniform stability theorem, weakened to existence of a bounded difference
from an exact Wright-convex function (the published theorem bounds it by θB/2).
Only positive error and nonempty open convex subsets of the real line are used. -/
def Mrowiec2003 : Prop :=
  ∀ (I : Set ℝ) (f : ℝ → ℝ) (B : ℝ),
    IsOpen I → Convex ℝ I → I.Nonempty → 0 < B → WrightBound I f B →
    ∃ (v : ℝ → ℝ) (C : ℝ), WrightBound I v 0 ∧
      (∀ x ∈ I, |f x-v x| ≤ C)

/-- Ng 1987 Corollary 5, as stated and reproved in Páles 2020, p.143,
DOI 10.2478/amsil-2020-0010: exact Wright-convex decomposition. -/
def Ng1987 : Prop :=
  ∀ (I : Set ℝ) (v : ℝ → ℝ), IsOpen I → Convex ℝ I → I.Nonempty →
    WrightBound I v 0 →
    ∃ (A : ℝ →+ ℝ) (g : ℝ → ℝ), ConvexOn ℝ I g ∧
      (∀ x ∈ I, v x=A x+g x)

/-- Páles 2003, Corollary 4 (reverse direction), printed pp.251–252,
DOI 10.1090/S0002-9939-02-06552-8: the ordinary one-sided inequality.
The additive correction and the conversion from two-point to one-point
are NOT part of this input. -/
def Pales2003 : Prop :=
  ∀ (I : Set ℝ) (u : ℝ → ℝ) (D E : ℝ),
    IsOpen I → Convex ℝ I → I.Nonempty → 0 ≤ D → 0 ≤ E →
    OneSided I u D E →
    ∃ g h l : ℝ → ℝ, ConvexOn ℝ I g ∧
      (∀ x ∈ I, |h x| ≤ D/2) ∧
      (∀ x ∈ I, ∀ y ∈ I, |l x-l y| ≤ E*|x-y|) ∧
      (∀ x ∈ I, u x=g x+h x+l x)

/-- Convex functions are bounded on an internal closed segment;
an elementary chord and reflected-point proof avoids any continuity input. -/
theorem convex_segmentBounded {I : Set ℝ} {g : ℝ → ℝ} (hg : ConvexOn ℝ I g) :
    SegmentBounded I g := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact ⟨|g a|, fun x hx => by have : x = a := le_antisymm hx.2 hx.1; simp [this]⟩
  let M := max (g a) (g b)
  have hu : ∀ x ∈ Icc a b, g x ≤ M := by
    intro x hx
    let t := (x-a)/(b-a)
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hab)
    have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hlt)).2 (by linarith [hx.2])
    have he : (1-t)*a+t*b=x := by dsimp [t]; field_simp [ne_of_gt (sub_pos.mpr hlt)]; ring
    have H : g ((1-t) • a+t • b) ≤ (1-t) • g a+t • g b :=
      hg.2 ha hb (sub_nonneg.mpr ht1) ht (by ring)
    rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, he] at H
    exact H.trans (by
      have hma := mul_le_mul_of_nonneg_left (le_max_left (g a) (g b)) (sub_nonneg.mpr ht1)
      have hmb := mul_le_mul_of_nonneg_left (le_max_right (g a) (g b)) ht
      dsimp [M]
      linarith)
  refine ⟨|M|+2*|g ((a+b)/2)|, ?_⟩
  intro x hx
  have hy : a+b-x ∈ Icc a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hi := hg.1.ordConnected.out ha hb hx
  have hj := hg.1.ordConnected.out ha hb hy
  have H : g ((1/2:ℝ) • x+(1/2:ℝ) • (a+b-x)) ≤ (1/2:ℝ) • g x+(1/2:ℝ) • g (a+b-x) :=
    hg.2 hi hj (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul] at H
  rw [show (1/2:ℝ)*x+1/2*(a+b-x)=(a+b)/2 by ring] at H
  rw [abs_le]
  constructor
  · have hh := hu (a+b-x) hy
    linarith [le_abs_self M, neg_abs_le (g ((a+b)/2))]
  · have hh := hu x hx
    linarith [le_abs_self M, abs_nonneg (g ((a+b)/2))]

theorem mixed_sub_additive {I : Set ℝ} {f : ℝ → ℝ} {δ ε : ℝ}
    (hf : Mixed I f δ ε) (A : ℝ →+ ℝ) : Mixed I (fun x => f x-A x) δ ε := by
  intro x hx y hy t ht ht1
  have H := hf x hx y hy t ht ht1
  have hA : A ((1-t)*x+t*y) + A (t*x+(1-t)*y)=A x + A y := by
    rw [← map_add, ← map_add]
    congr 1 <;> ring
  dsimp
  linarith

#print axioms convex_segmentBounded
#print axioms mixed_sub_additive
end MixedWright
