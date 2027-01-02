import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic
open MeasureTheory Set Finset Filter
open scoped ENNReal
namespace ZR
noncomputable section
structure MOrder (X : Type*) [MeasurableSpace X] where
  rel : X → X → Prop
  refl : ∀ x, rel x x
  trans : ∀ {x y z}, rel x y → rel y z → rel x z
  antisymm : ∀ {x y}, rel x y → rel y x → x=y
  meas : MeasurableSet {z : X × X | rel z.1 z.2}
variable {X : Type*} [MeasurableSpace X]
def iid (μ : Measure X) (n : ℕ) : Measure (Fin n → X) := Measure.pi (fun _=>μ)
instance (μ : Measure X) [IsProbabilityMeasure μ] (n : ℕ) : IsProbabilityMeasure (iid μ n) := by
  unfold iid; infer_instance
variable (O : MOrder X)
def greatAt {n : ℕ} (i : Fin n) : Set (Fin n → X) := {v | ∀ j, O.rel (v j) (v i)}
def leastAt {n : ℕ} (i : Fin n) : Set (Fin n → X) := {v | ∀ j, O.rel (v i) (v j)}
def G (n : ℕ) : Set (Fin n → X) := ⋃ i, greatAt O i
def L (n : ℕ) : Set (Fin n → X) := ⋃ i, leastAt O i
def C (n : ℕ) : Set (Fin n → X) := G O n ∩ L O n
def a (μ : Measure X) (n : ℕ) : ℝ := (iid μ n).real (G O n)
def b (μ : Measure X) (n : ℕ) : ℝ := (iid μ n).real (L O n)
def c (μ : Measure X) (n : ℕ) : ℝ := (iid μ n).real (C O n)
lemma greatAt_meas {n : ℕ} (i : Fin n) : MeasurableSet (greatAt O i) := by
  rw [show greatAt O i = ⋂ j : Fin n, (fun v : Fin n→X => (v j,v i)) ⁻¹' {z : X×X | O.rel z.1 z.2} by ext v; simp [greatAt]]
  exact MeasurableSet.iInter fun j => ((measurable_pi_apply j).prodMk (measurable_pi_apply i)) O.meas
lemma leastAt_meas {n : ℕ} (i : Fin n) : MeasurableSet (leastAt O i) := by
  rw [show leastAt O i = ⋂ j : Fin n, (fun v : Fin n→X => (v i,v j)) ⁻¹' {z : X×X | O.rel z.1 z.2} by ext v; simp [leastAt]]
  exact MeasurableSet.iInter fun j => ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) O.meas
lemma G_meas (n : ℕ) : MeasurableSet (G O n) := MeasurableSet.iUnion (greatAt_meas O)
lemma L_meas (n : ℕ) : MeasurableSet (L O n) := MeasurableSet.iUnion (leastAt_meas O)
lemma C_meas (n : ℕ) : MeasurableSet (C O n) := (G_meas O n).inter (L_meas O n)
def pairOrder : MOrder (ℝ × ℝ) where
  rel := (· ≤ ·)
  refl := le_refl
  trans := le_trans
  antisymm := le_antisymm
  meas := by
    change MeasurableSet ({z : (ℝ×ℝ)×(ℝ×ℝ) | z.1.1≤z.2.1} ∩ {z | z.1.2≤z.2.2})
    exact (measurableSet_le measurable_fst.fst measurable_snd.fst).inter
      (measurableSet_le measurable_fst.snd measurable_snd.snd)
def coordOrder (d : ℕ) : MOrder (Fin d → ℝ) where
  rel := (· ≤ ·)
  refl := le_refl
  trans := le_trans
  antisymm := le_antisymm
  meas := by
    rw [show {z : (Fin d→ℝ)×(Fin d→ℝ) | z.1≤z.2} = ⋂ i : Fin d, {z | z.1 i≤z.2 i} by ext z; simp [Pi.le_def]]
    exact MeasurableSet.iInter fun i => measurableSet_le ((measurable_pi_apply i).comp measurable_fst) ((measurable_pi_apply i).comp measurable_snd)
def realOrder : MOrder ℝ where
  rel := (· ≤ ·)
  refl := le_refl
  trans := le_trans
  antisymm := le_antisymm
  meas := measurableSet_le measurable_fst measurable_snd
lemma prob_bounds (μ : Measure X) [IsProbabilityMeasure μ] (S : Set X) : 0≤μ.real S ∧ μ.real S≤1 := by
  exact ⟨measureReal_nonneg, by simpa [Measure.real] using (measureReal_mono (μ:=μ) (subset_univ S))⟩
lemma a_bounds (μ : Measure X) [IsProbabilityMeasure μ] (n : ℕ) : 0≤a O μ n ∧ a O μ n≤1 := prob_bounds _ _
lemma b_bounds (μ : Measure X) [IsProbabilityMeasure μ] (n : ℕ) : 0≤b O μ n ∧ b O μ n≤1 := prob_bounds _ _
lemma c_bounds (μ : Measure X) [IsProbabilityMeasure μ] (n : ℕ) : 0≤c O μ n ∧ c O μ n≤1 := prob_bounds _ _
end
end ZR
