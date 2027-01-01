import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
namespace BMR
open MeasureTheory Set
open scoped ENNReal
noncomputable section

def unitMeasure : Measure ℝ := volume.restrict (Icc 0 1)
instance : IsFiniteMeasure unitMeasure where
  measure_univ_lt_top := by
    simp [unitMeasure,Measure.restrict_apply,Real.volume_Icc]

abbrev RealLp (p : ℝ≥0∞) := Lp ℝ p unitMeasure
abbrev ComplexLp (p : ℝ≥0∞) := Lp ℂ p unitMeasure

def endpoint (n : ℕ) : ℝ := (1/2)^(n+1)
lemma endpoint_pos (n : ℕ) : 0<endpoint n := by unfold endpoint; positivity
lemma endpoint_anti : StrictAnti endpoint := by
  apply strictAnti_nat_of_succ_lt
  intro n
  have hn := endpoint_pos n
  simp only [endpoint,pow_succ (1/2:ℝ) (n+1)]
  change endpoint n * (1/2) < endpoint n
  linarith
lemma endpoint_le (n : ℕ) : endpoint n ≤ 1/2 := by
  have H := endpoint_anti.antitone (Nat.zero_le n)
  simpa [endpoint] using H

def cell (a : ℝ) (n : ℕ) : Set ℝ := Ioc (a+endpoint (n+1)) (a+endpoint n)

lemma cell_subset {a : ℝ} (ha : 0≤a) (ha' : a≤1/2) (n : ℕ) :
    cell a n ⊆ Icc (0:ℝ) 1 := by
  intro x hx
  obtain ⟨hl,hu⟩ := hx
  exact ⟨by linarith [endpoint_pos (n+1)],by linarith [endpoint_le n]⟩

lemma cell_pairwise (a : ℝ) : Pairwise (fun i j => Disjoint (cell a i) (cell a j)) := by
  intro i j hne
  refine disjoint_left.mpr ?_
  intro x hx hy
  obtain ⟨hil,hiu⟩ := hx
  obtain ⟨hjl,hju⟩ := hy
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · have H := endpoint_anti.antitone (show i + 1 ≤ j by omega)
    linarith
  · have H := endpoint_anti.antitone (show j + 1 ≤ i by omega)
    linarith

lemma cell_opposite (i j : ℕ) : Disjoint (cell 0 i) (cell (1/2) j) := by
  refine disjoint_left.mpr ?_
  intro x hx hy
  obtain ⟨hxl,hxu⟩ := hx
  obtain ⟨hyl,hyu⟩ := hy
  linarith [endpoint_le i,endpoint_pos (j+1)]

lemma cell_mass {a : ℝ} (ha : 0≤a) (ha' : a≤1/2) (n : ℕ) :
    unitMeasure (cell a n) = ENNReal.ofReal (endpoint n-endpoint (n+1)) := by
  rw [unitMeasure,Measure.restrict_apply (show MeasurableSet (cell a n) from measurableSet_Ioc),
    inter_eq_left.mpr (cell_subset ha ha' n)]
  unfold cell
  rw [Real.volume_Ioc]
  congr 1
  ring

lemma cell_mass_real_pos {a : ℝ} (ha : 0≤a) (ha' : a≤1/2) (n : ℕ) :
    0 < unitMeasure.real (cell a n) := by
  rw [Measure.real,cell_mass ha ha',ENNReal.toReal_ofReal (by exact sub_nonneg.mpr (endpoint_anti (Nat.lt_succ_self n)).le)]
  exact sub_pos.mpr (endpoint_anti (Nat.lt_succ_self n))

def normalized (p : ℝ≥0∞) (a : ℝ) (n : ℕ) : RealLp p :=
  indicatorConstLp p (show MeasurableSet (cell a n) from measurableSet_Ioc)
    (measure_ne_top unitMeasure _) ((unitMeasure.real (cell a n) ^ (1 / p.toReal))⁻¹)

lemma normalized_norm (p : ℝ≥0∞) [Fact (1≤p)] (hp : p≠∞)
    {a : ℝ} (ha : 0≤a) (ha' : a≤1/2) (n : ℕ) :
    ‖normalized p a n‖=1 := by
  have h0 : p≠0 := (zero_lt_one.trans_le (show 1≤p from Fact.out)).ne'
  rw [normalized,norm_indicatorConstLp h0 hp,Real.norm_eq_abs]
  have hpos : 0 < unitMeasure.real (cell a n) ^ (1 / p.toReal) :=
    Real.rpow_pos_of_pos (cell_mass_real_pos ha ha' n) _
  rw [abs_of_pos (inv_pos.mpr hpos),inv_mul_cancel₀ hpos.ne']

lemma normalized_off (p : ℝ≥0∞) (a : ℝ) (n : ℕ) :
    ∀ᵐ x ∂unitMeasure, x∉cell a n → normalized p a n x = 0 := by
  exact indicatorConstLp_coeFn_notMem

lemma normalized_disjoint (p : ℝ≥0∞) (a b : ℝ) (i j : ℕ)
    (h : Disjoint (cell a i) (cell b j)) :
    ∀ᵐ x ∂unitMeasure, normalized p a i x=0 ∨ normalized p b j x=0 := by
  filter_upwards [normalized_off p a i,normalized_off p b j] with x hx hy
  by_cases hm : x∈cell a i
  · exact Or.inr (hy (fun H => disjoint_left.mp h hm H))
  · exact Or.inl (hx hm)
end
end BMR
