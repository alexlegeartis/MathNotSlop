import Functional
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FinCases
noncomputable section
namespace Matk
open Set Filter MeasureTheory
open scoped ENNReal

abbrev Ω2 := Fin 2
def atom (w : ℝ) : Measure Ω2 := ENNReal.ofReal w • (Measure.dirac 0+Measure.dirac 1)
def support (x : Ω2→ℝ) : Set Ω2 := {j|x j≠0}
def coord (x : Ω2→ℝ) : Vec := (x 0,x 1)
def Nonnegative (x : Ω2→ℝ) : Prop := ∀ j,0 ≤ x j
def NontrivialMeasure (μ : Measure Ω2) : Prop :=
  ∃ A B : Set Ω2, MeasurableSet A ∧ MeasurableSet B ∧ Disjoint A B ∧
    0<μ A ∧ μ A<⊤ ∧ 0<μ B ∧ μ B<⊤

theorem atom_singleton (w : ℝ) (j : Ω2) : atom w {j}=ENNReal.ofReal w := by
  fin_cases j <;> simp [atom,Measure.smul_apply,Measure.add_apply,Measure.dirac_apply',Fin.zero_ne_one]
theorem atom_nontrivial {w : ℝ} (hw : 0<w) : NontrivialMeasure (atom w) := by
  refine ⟨{0},{1},measurableSet_singleton _,measurableSet_singleton _,?_,?_,?_,?_,?_⟩
  · simp
  all_goals rw [atom_singleton]
  · exact ENNReal.ofReal_pos.mpr hw
  · exact ENNReal.ofReal_lt_top
  · exact ENNReal.ofReal_pos.mpr hw
  · exact ENNReal.ofReal_lt_top

theorem atom_integrable (w : ℝ) (x : Ω2→ℝ) : Integrable x (atom w) := by
  have h0 : Integrable x (Measure.dirac 0) := integrable_dirac (by simp)
  have h1 : Integrable x (Measure.dirac 1) := integrable_dirac (by simp)
  unfold atom
  exact (h0.add_measure h1).smul_measure ENNReal.ofReal_ne_top
theorem all_simple_integrable (w : ℝ) (x : Ω2→ℝ) :
    ∃ z : MeasureTheory.SimpleFunc Ω2 ℝ, (fun j=>z j)=x ∧ Integrable z (atom w) :=
  ⟨SimpleFunc.ofFinite x,rfl,atom_integrable w _⟩
theorem atom_integral {w : ℝ} (hw : 0 ≤ w) (g : Ω2→ℝ) :
    (∫ j,g j ∂(atom w))=w*(g 0+g 1) := by
  have h0 : Integrable g (Measure.dirac 0) := integrable_dirac (by simp)
  have h1 : Integrable g (Measure.dirac 1) := integrable_dirac (by simp)
  unfold atom
  rw [integral_smul_measure,integral_add_measure h0 h1,integral_dirac,integral_dirac,ENNReal.toReal_ofReal hw,smul_eq_mul]

-- The original P_g uses integration over the nonzero support and returns
-- zero on a null support. For g(0)=0 this is exactly the vector formula.
def Psource {g : ℝ→ℝ} (hg : Good g) (w : ℝ) (x : Ω2→ℝ) :=
  if 0<atom w (support x) then invG hg (∫ j in support x,g |x j| ∂(atom w)) else 0

theorem coord_NN {x : Ω2→ℝ} (hx : Nonnegative x) : NN (coord x) := ⟨hx 0,hx 1⟩
theorem coord_add (x y : Ω2→ℝ) : coord (x+y)=coord x+coord y := rfl
theorem coord_zero : coord (0:Ω2→ℝ)=0 := rfl
theorem coord_ne {x : Ω2→ℝ} (hx : x≠0) : coord x≠0 := by
  intro hh
  apply hx
  funext j
  fin_cases j
  · exact congrArg Prod.fst hh
  · exact congrArg Prod.snd hh

theorem support_integral {g : ℝ→ℝ} (hg : Good g) {x : Ω2→ℝ} (hx : Nonnegative x)
    {w : ℝ} (hw : 0 ≤ w) :
    (∫ j in support x,g |x j| ∂(atom w))=Energy g w (coord x) := by
  have hs : MeasurableSet (support x) := (support x).to_countable.measurableSet
  rw [←integral_indicator hs]
  have hEq : (support x).indicator (fun j=>g |x j|)=(fun j=>g (x j)) := by
    funext j
    by_cases hj : x j=0
    · have hnot : j∉support x := by simp [support,hj]
      rw [indicator_of_notMem hnot,hj,hg.zero]
    · have hmem : j∈support x := hj
      rw [indicator_of_mem hmem,abs_of_nonneg (hx j)]
  rw [hEq,atom_integral hw]
  rfl

theorem Psource_eq {g : ℝ→ℝ} (hg : Good g) {w : ℝ} (hw : 0<w) {x : Ω2→ℝ}
    (hx : Nonnegative x) : Psource hg w x=P hg w (coord x) := by
  unfold Psource
  split_ifs with hp
  · rw [support_integral hg hx hw.le]
    rfl
  · have hx0 : ∀j,x j=0 := by
      intro j
      by_contra hj
      have hh : {j}⊆support x := by
        intro z hz
        have h : z=j := Set.mem_singleton_iff.mp hz
        subst z
        exact hj
      have hμ : 0<atom w {j} := by rw [atom_singleton]; exact ENNReal.ofReal_pos.mpr hw
      exact hp (hμ.trans_le (measure_mono hh))
    have hc : coord x=0 := Prod.ext (hx0 0) (hx0 1)
    rw [hc,P_zero hg]

theorem source_triangle {g : ℝ→ℝ} (hg : Good g) {w : ℝ} (hw : 0<w) (hD : ScalarStrict hg w)
    {x y : Ω2→ℝ} (hx : Nonnegative x) (hy : Nonnegative y) :
    Psource hg w (x+y) ≤ Psource hg w x+Psource hg w y := by
  have hxy : Nonnegative (x+y) := fun j=>add_nonneg (hx j) (hy j)
  rw [Psource_eq hg hw hxy,Psource_eq hg hw hx,Psource_eq hg hw hy,coord_add]
  exact triangle hg hw hD (coord_NN hx) (coord_NN hy)
theorem source_triangle_strict {g : ℝ→ℝ} (hg : Good g) {w : ℝ} (hw : 0<w) (hD : ScalarStrict hg w)
    {x y : Ω2→ℝ} (hx : Nonnegative x) (hy : Nonnegative y) (hx0 : x≠0) (hy0 : y≠0) :
    Psource hg w (x+y)<Psource hg w x+Psource hg w y := by
  have hxy : Nonnegative (x+y) := fun j=>add_nonneg (hx j) (hy j)
  rw [Psource_eq hg hw hxy,Psource_eq hg hw hx,Psource_eq hg hw hy,coord_add]
  exact triangle_strict hg hw hD (coord_NN hx) (coord_NN hy) (coord_ne hx0) (coord_ne hy0)

theorem positive_bijection {g : ℝ→ℝ} (hg : Good g) : Set.BijOn g (Ioi 0) (Ioi 0) := by
  refine ⟨fun x hx=>hg.pos hx,?_,?_⟩
  · intro x hx y hy he
    exact hg.inject (le_of_lt hx) (le_of_lt hy) he
  · intro s hs
    exact ⟨invG hg s,inv_pos hg hs,g_inv hg hs.le⟩

#print axioms Matk.atom_nontrivial
#print axioms Matk.all_simple_integrable
#print axioms Matk.Psource_eq
#print axioms Matk.source_triangle_strict
#print axioms Matk.positive_bijection
