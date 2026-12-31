import Boundary
import Exponential
import TwoAtoms
noncomputable section
namespace Matk
open Set Filter MeasureTheory
open scoped ENNReal Topology

-- Precise literal source functional: each family of nonnegative simple
-- functions is all nonnegative functions on the actual finite measure space.
def SourceSubadd {g : ℝ→ℝ} (hg : Good g) (w : ℝ) : Prop :=
  ∀ x y : Ω2→ℝ, Nonnegative x → Nonnegative y →
    Psource hg w (x+y) ≤ Psource hg w x+Psource hg w y
def SourceStrict {g : ℝ→ℝ} (hg : Good g) (w : ℝ) : Prop :=
  ∀ x y : Ω2→ℝ, Nonnegative x → Nonnegative y → x≠0 → y≠0 →
    Psource hg w (x+y)<Psource hg w x+Psource hg w y

-- Finite-asymptotic-slope question, including the motivating growth
-- condition in the paragraph immediately before Conjecture 2.4 on p299.
-- External premise is precisely the published known base addition
-- concavity, not a condition on the perturbation.
theorem finite_slope_counterexample (prior : ClassicalBaseConcavity) :
    NontrivialMeasure (atom (1/4)) ∧ Set.BijOn f (Ioi 0) (Ioi 0) ∧
    (¬ ConvexOn ℝ (Ioi 0) f) ∧ Tendsto (fun x:ℝ=>f x/x) atTop (𝓝 1) ∧
    SourceSubadd f_good (1/4) ∧ SourceStrict f_good (1/4) := by
  have hD:=finite_scalar_strict (closed_midpoint prior)
  exact ⟨atom_nontrivial (by norm_num),positive_bijection f_good,f_nonconvex,f_slope,
    fun _ _ hx hy=>source_triangle f_good (by norm_num) hD hx hy,
    fun _ _ hx hy hx0 hy0=>source_triangle_strict f_good (by norm_num) hD hx hy hx0 hy0⟩

-- The infinite-slope counterexample is entirely unconditional, hence also
-- refutes the unrestricted conjecture without using base concavity.
theorem infinite_slope_counterexample :
    NontrivialMeasure (atom 2) ∧ Set.BijOn F (Ioi 0) (Ioi 0) ∧
    (¬ ConvexOn ℝ (Ioi 0) F) ∧ Tendsto (fun x:ℝ=>F x/x) atTop atTop ∧
    SourceSubadd F_good 2 ∧ SourceStrict F_good 2 :=
  ⟨atom_nontrivial (by norm_num),positive_bijection F_good,F_nonconvex,F_slope,
    fun _ _ hx hy=>source_triangle F_good (by norm_num) exponential_scalar_strict hx hy,
    fun _ _ hx hy hx0 hy0=>source_triangle_strict F_good (by norm_num) exponential_scalar_strict hx hy hx0 hy0⟩

-- Restricted to actual two-atom spaces and increasing continuous
-- bijections, still enough to refute the source universal conjecture.
def Conjecture24 : Prop :=
  ∀ (w : ℝ), 0<w → NontrivialMeasure (atom w) →
    ∀ (g : ℝ→ℝ) (hg : Good g), SourceSubadd hg w → ConvexOn ℝ (Ioi 0) g

theorem conjecture24_false : ¬ Conjecture24 := by
  intro h
  have hh:=infinite_slope_counterexample
  exact hh.2.2.1 (h 2 (by norm_num) hh.1 F F_good hh.2.2.2.2.1)

-- For the source proof's strict interpretation of "sharp for all not
-- proportional functions", our strictness on every nonzero pair suffices.
def Nonproportional (x y : Ω2→ℝ) : Prop :=
  ¬ ∃ c : ℝ, x=c•y ∨ y=c•x
theorem nonproportional_nonzero {x y : Ω2→ℝ} (h : Nonproportional x y) :
    x≠0 ∧ y≠0 := by
  constructor
  · intro hx; exact h ⟨0,Or.inl (by rw [hx,zero_smul])⟩
  · intro hy; exact h ⟨0,Or.inr (by rw [hy,zero_smul])⟩

def Theorem21Strict : Prop :=
  ∀ (w : ℝ), 0<w → NontrivialMeasure (atom w) →
    ∀ (g : ℝ→ℝ) (hg : Good g), SourceSubadd hg w →
    (∀ x y : Ω2→ℝ, Nonnegative x → Nonnegative y → Nonproportional x y →
      Psource hg w (x+y)<Psource hg w x+Psource hg w y) →
    Tendsto (fun x:ℝ=>g x/x) atTop atTop → ConvexOn ℝ (Ioi 0) g

theorem theorem21_strict_false : ¬ Theorem21Strict := by
  intro h
  have hh:=infinite_slope_counterexample
  have hs : ∀ x y : Ω2→ℝ, Nonnegative x → Nonnegative y → Nonproportional x y →
      Psource F_good 2 (x+y)<Psource F_good 2 x+Psource F_good 2 y := by
    intro x y hx hy hp
    obtain ⟨hx0,hy0⟩:=nonproportional_nonzero hp
    exact hh.2.2.2.2.2 x y hx hy hx0 hy0
  exact hh.2.2.1 (h 2 (by norm_num) hh.1 F F_good hh.2.2.2.2.1 hs hh.2.2.2.1)

-- Explicit refutation of the restricted interval in proof Eq.(6), for the
-- exact generating example with s=F(2), a=2, t approaching s. This
-- quantitative version proves the claimed obstruction directly instead
-- of requiring separate derivative-limit premises.
theorem equation6_no_solution {r : ℝ} (hr : 0<r) (hrs : r ≤ 1/1000) :
    let s:=sourceS
    let t:=sourceT r
    let y:=sourceY s t
    0<s ∧ s<t ∧ 0<y ∧ ¬∃ x : ℝ,0<x ∧ x<y ∧ F (x+y)-F x=(t-s)/4 := by
  have h:=source_gap hr hrs
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  rintro ⟨x,hx,hx',he⟩
  exact (ne_of_lt (h.2.2.2 x hx.le hx'.le)) he

-- The examples do not belong to the positive range from the source
-- Theorem2.2: all masses are <1 in the first, and every nonempty
-- measurable set has mass >1 in the second.
theorem finite_total_mass : atom (1/4) univ=ENNReal.ofReal (1/2) := by
  norm_num [atom,Measure.smul_apply,Measure.add_apply,←ENNReal.ofReal_add]
theorem finite_no_large_mass (A B : Set Ω2) (h : Disjoint A B) :
    atom (1/4) A+atom (1/4) B<1 := by
  have hm := measure_mono (μ:=atom (1/4)) (show A∪B⊆univ from subset_univ _)
  rw [measure_union h B.to_countable.measurableSet,finite_total_mass] at hm
  exact hm.trans_lt (by norm_num)
theorem infinite_nonempty_mass {A : Set Ω2} (h : A.Nonempty) : 1<atom 2 A := by
  obtain ⟨j,hj⟩:=h
  have hh:=measure_mono (μ:=atom 2) (Set.singleton_subset_iff.mpr hj)
  rw [atom_singleton] at hh
  exact (by norm_num : (1:ENNReal)<ENNReal.ofReal 2).trans_le hh

#print axioms Matk.finite_slope_counterexample
#print axioms Matk.infinite_slope_counterexample
#print axioms Matk.conjecture24_false
#print axioms Matk.theorem21_strict_false
#print axioms Matk.equation6_no_solution
#print axioms Matk.finite_no_large_mass
#print axioms Matk.infinite_nonempty_mass
