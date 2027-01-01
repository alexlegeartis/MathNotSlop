import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology RealInnerProductSpace BigOperators
namespace Baratchart
noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
def B (n : ℕ) : Set (E n) := ball 0 1
def S (n : ℕ) (r : ℝ) : Set (E n) := sphere 0 r
def ctr (n : ℕ) (c : ℝ) : E n :=
  if h : 0<n then EuclideanSpace.single ⟨0,h⟩ c else 0
def disk (n : ℕ) (c r : ℝ) : Set (E n) :=
  {x | ∀ i : Fin n, i.val=0 → x i=c} ∩ closedBall (ctr n c) r
def A (n : ℕ) : Set (E n) := disk n (3/4) (1/128)
def D (n : ℕ) : Set (E n) := disk n 0 (1/4)
def K (n : ℕ) (r : ℝ) : Set (E n) := S n r ∪ A n
def Kzero (n : ℕ) : Set (E n) := S n (1/2) ∪ D n

/-- Scalar fundamental solution with the prescribed normalization.
At z=0 its real-valued representative is assigned the usual totalized
Lean value; potential integrals are used only away from source support,
or as locally integrable representatives. -/
def scalar (n : ℕ) (t : ℝ) : ℝ :=
  if n=2 then -Real.log t else (t^(n-2))⁻¹
def ker (n : ℕ) (z : E n) : ℝ := scalar n ‖z‖
def pot (n : ℕ) (μ : Measure (E n)) (x : E n) : ℝ :=
  ∫ y, ker n (x-y) ∂μ

def prob {n : ℕ} (μ : Measure (E n)) : Prop := μ univ=1
def carried {n : ℕ} (μ : Measure (E n)) (C : Set (E n)) : Prop := μ Cᶜ=0
def compactInside {n : ℕ} (C : Set (E n)) : Prop := IsCompact C ∧ C⊆B n

/-- Actual normalized Hausdorff surface area (normalization cancels
the convention-dependent multiplicative constant). -/
def area (n : ℕ) (C : Set (E n)) : Measure (E n) :=
  (μH[((n-1:ℕ):ℝ)] C)⁻¹ • (μH[((n-1:ℕ):ℝ)] : Measure (E n)).restrict C
def sigma (n : ℕ) (r : ℝ) := area n (S n r)
def rho (n : ℕ) := area n (A n)
def rhoD (n : ℕ) := area n (D n)

def half : ℝ≥0∞ := (2:ℝ≥0∞)⁻¹
def mu (n : ℕ) (r : ℝ) : Measure (E n) := half • sigma n r+half • rho n
def eta (n : ℕ) : Measure (E n) := half • Measure.dirac (0:E n)+half • rho n
def commonF (n : ℕ) (x : E n) : ℝ := (ker n x+pot n (rho n) x)/2

/-- Genuine finite atomic probabilities, with duplicate nodes merged in
the positive finite support; the budget is its actual cardinality. -/
structure Atom (n : ℕ) where
  w : E n →₀ ℝ
  nonneg : ∀ x,0≤w x
  total : ∑ x ∈ w.support,w x=1
  inside : ∀ x∈w.support, ‖x‖<1

def potA {n : ℕ} (a : Atom n) (x : E n) : ℝ :=
  ∑ y∈a.w.support, a.w y * ker n (x-y)
def atomMeasure {n : ℕ} (a : Atom n) : Measure (E n) :=
  ∑ y∈a.w.support, ENNReal.ofReal (a.w y) • Measure.dirac y
def atomCount {n : ℕ} (a : Atom n) := a.w.support.card
def countMeasure {n : ℕ} (a : Atom n) : Measure (E n) :=
  ((atomCount a : ℝ≥0∞)⁻¹) • (∑ y∈a.w.support,Measure.dirac y)
def at0 (n : ℕ) : Atom n where
  w := Finsupp.single 0 1
  nonneg x := by rw [Finsupp.single_apply]; split <;> norm_num
  total := by simp
  inside x hx := by simp at hx; subst x; simp
@[simp] lemma at0_count (n : ℕ) : atomCount (at0 n)=1 := by simp [atomCount,at0]
lemma atomCount_pos {n : ℕ} (a : Atom n) : 0<atomCount a := by
  by_contra hn
  have he : a.w.support=∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos hn)
  have ht := a.total
  rw [he,Finset.sum_empty] at ht
  norm_num at ht
lemma at0_pot (n : ℕ) (x : E n) : potA (at0 n) x=ker n x := by simp [potA,at0]
lemma at0_measure (n : ℕ) : atomMeasure (at0 n)=Measure.dirac (0:E n) := by
  simp [atomMeasure,at0]
lemma at0_count_measure (n : ℕ) : countMeasure (at0 n)=Measure.dirac (0:E n) := by
  simp [countMeasure,at0,atomCount]
lemma atom_weight_pos {n : ℕ} (a : Atom n) {y:E n} (hy : y∈a.w.support) : 0<a.w y :=
  lt_of_le_of_ne (a.nonneg y) (Ne.symm (Finsupp.mem_support_iff.mp hy))

/-- The nonnegative upper bounds on the actual uniform boundary error.
The infimum equals the infimum of C(sphere)-norm errors. -/
def Fits {n : ℕ} (F : E n→ℝ) (a : Atom n) (e : ℝ) : Prop :=
  0≤e ∧ ∀ x∈S n 1, |potA a x-F x|≤e
def errors {n : ℕ} (F : E n→ℝ) (N : ℕ) : Set ℝ :=
  {e | ∃ a : Atom n, atomCount a≤N ∧ Fits F a e}
def err {n : ℕ} (F : E n→ℝ) (N : ℕ) : ℝ := sInf (errors F N)
def optimal {n : ℕ} (F : E n→ℝ) (N : ℕ) (a : Atom n) : Prop :=
  atomCount a≤N ∧ Fits F a (err F N)

/-- Dirichlet Green kernel of the unit ball by Kelvin images:
H uses q = sqrt(1 - 2<x,y> + |x|²|y|²).
The Green kernel has +∞ on the diagonal, including dimension two. -/
def q (n : ℕ) (x y : E n) : ℝ :=
  Real.sqrt (1 - 2 * inner ℝ x y + ‖x‖^2 * ‖y‖^2)
def H (n : ℕ) (x y : E n) : ℝ := scalar n (q n x y)
def G (n : ℕ) (x y : E n) : ℝ≥0∞ :=
  if x=y then ∞ else ENNReal.ofReal (ker n (x-y)-H n x y)
def energy (n : ℕ) (l : Measure (E n)) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, G n x y ∂l ∂l
def admissible {n : ℕ} (C : Set (E n)) (l : Measure (E n)) : Prop :=
  prob l ∧ carried l C
def equilibrium {n : ℕ} (C : Set (E n)) (l : Measure (E n)) : Prop :=
  admissible C l ∧ ∀ μ, admissible C μ → energy n l≤energy n μ

/-- Poisson kernel relative to normalized sphere surface area. -/
def poisson (n : ℕ) (r : ℝ) (y z : E n) : ℝ :=
  (r^2-‖y‖^2)*r^(n-2)/(‖z-y‖^n)
def poissonDensity (n : ℕ) (z : E n) : ℝ := ∫ y,poisson n (1/2) y z ∂rhoD n
def eps (n : ℕ) : ℝ := (2:ℝ)⁻¹ ^ (n+1)
def sphereDensity (n : ℕ) (z : E n) : ℝ := 1-eps n*poissonDensity n z
def muZero (n : ℕ) : Measure (E n) :=
  (sigma n (1/2)).withDensity (fun z=>ENNReal.ofReal (sphereDensity n z))+
  ENNReal.ofReal (eps n) • rhoD n
end
end Baratchart
