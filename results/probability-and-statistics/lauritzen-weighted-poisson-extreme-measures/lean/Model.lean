import Tilt
import Stable
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Constructions.Pi

noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators Topology ENNReal
namespace Lauritzen

-- Actual probability laws on the full product of countable coordinate spaces.
-- The measurable structure is the product sigma-field, not an abstract set of
-- arbitrary arrays of cylinder values.
abbrev Omega := ℕ → ℕ
abbrev Law := Measure Omega

def total (n:ℕ) (ω:Omega) : ℕ := ∑ i∈Finset.range n,(i+1)*ω i

def cyl (x:List ℕ) : Set Omega := {ω | ∀ i:Fin x.length, ω i.val=x.get i}
def totalEvent (n t:ℕ) : Set Omega := {ω | total n ω=t}

lemma cyl_measurable (x:List ℕ) : MeasurableSet (cyl x) := by
  have he : cyl x=⋂ i:Fin x.length,{ω : Omega | ω i.val=x.get i} := by ext ω; simp [cyl]
  rw [he]; apply MeasurableSet.iInter
  intro i
  exact (show Measurable (fun ω:Omega=>ω i.val) from measurable_pi_apply _) (measurableSet_singleton (x.get i))
lemma total_measurable (n:ℕ) : Measurable (total n) := by
  unfold total; fun_prop
lemma totalEvent_measurable (n t:ℕ) : MeasurableSet (totalEvent n t) := total_measurable n (measurableSet_singleton t)
lemma total_mono (ω:Omega) : Monotone (fun n=>total n ω) := by
  intro m n hm; unfold total
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm) (by intros; positivity)

-- Atomwise conditional-prefix equation for every total with positive mass.
-- Multiplication rather than division also treats zero-probability totals.
-- Requiring all shorter prefixes is exactly requiring the corresponding
-- marginals of the given full n-coordinate conditional distribution.
def Member (P:Law) : Prop := P univ=1 ∧ ∀ n t:ℕ,0<n → ∀ x:List ℕ,x.length≤n →
  P.real (cyl x ∩ totalEvent n t)=P.real (totalEvent n t)*kernel n t x

def Extreme (P:Law) : Prop := Member P ∧ ∀ Q R:Law, Member Q → Member R →
  ∀ a:ℝ,0<a → a<1 → P=ENNReal.ofReal a • Q+ENNReal.ofReal (1-a) • R → Q=P ∧ R=P

def ProductAt (θ:ℝ) (P:Law) : Prop := P univ=1 ∧ ∀ x:List ℕ, P.real (cyl x)=productAtom θ x

def FiniteAt (y:ℕ) (P:Law) : Prop := P univ=1 ∧ ∀ x:List ℕ,
  P.real (cyl x)=kernel (max 1 (max y x.length)) y x

-- Exact older mathematical inputs. The first is Lauritzen (1980), §5 p.19:
-- for an extreme law the conditional cylinder estimates converge a.s. to
-- their probabilities. We use only existence of one common sample path.
-- The second is the already-proved extremality of the two displayed families
-- (Lauritzen 1980 p.10, 1988 Ex.9.20 pp.121–125), NOT their exhaustion.
def BoundaryPrior : Prop := ∀ P:Law, Extreme P → ∃ ω:Omega, ∀ x:List ℕ,
  Tendsto (fun n=>kernel (n+1) (total (n+1) ω) x) atTop (𝓝 (P.real (cyl x)))
def ListedPrior : Prop :=
    (∀ θ:ℝ,1≤θ → ∀ P:Law, ProductAt θ P → Extreme P) ∧
    (∀ y:ℕ,∀ P:Law, FiniteAt y P → Extreme P)

lemma first_atom (P:Law) (hP:P univ=1) : ∃ a:ℕ,0<P.real (cyl [a]) := by
  haveI : IsProbabilityMeasure P := ⟨hP⟩
  by_contra! h
  have hzero : ∀ a:ℕ,P (cyl [a])=0 := by
    intro a
    have H : P.real (cyl [a])=0 := le_antisymm (h a) ENNReal.toReal_nonneg
    exact (measureReal_eq_zero_iff (measure_ne_top P _)).mp H
  have he : (⋃ a:ℕ,cyl [a]) = univ := by
    ext ω; simp only [mem_iUnion,mem_univ,iff_true]
    refine ⟨ω 0,?_⟩
    change ∀ i:Fin ([ω 0]:List ℕ).length, ω i.val=([ω 0]:List ℕ).get i
    intro i
    have hi : i.val=0 := by have H:=i.isLt; change i.val<1 at H; omega
    simp [hi]
  have H := measure_iUnion_le (μ:=P) (fun a:ℕ=>cyl [a])
  rw [he,hP] at H
  simp [hzero] at H

end Lauritzen
