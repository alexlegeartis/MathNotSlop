import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic
open MeasureTheory intervalIntegral
namespace Layer
noncomputable section
def step (x t : ℝ) : ℝ := if t < x then 1 else 0
lemma anti (x : ℝ) : Antitone (step x) := by
  intro t u h
  unfold step
  split_ifs <;> linarith
lemma area {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) :
    (∫ t in (0:ℝ)..1, step x t) = x := by
  rw [← integral_add_adjacent_intervals
    ((anti x).intervalIntegrable : IntervalIntegrable (step x) volume 0 x)
    ((anti x).intervalIntegrable : IntervalIntegrable (step x) volume x 1)]
  have a : (∫ t in (0:ℝ)..x, step x t) = ∫ _ in (0:ℝ)..x, (1:ℝ) :=
    integral_congr_Ioo_of_le hx fun _ ht => if_pos ht.2
  have b : (∫ t in x..1, step x t) = ∫ _ in x..1, (0:ℝ) :=
    integral_congr_Ioo_of_le h1 fun _ ht => if_neg (not_lt.mpr ht.1.le)
  rw [a,b]
  simp
variable {V : Type*} [Fintype V]
def levels (q : V → ℝ) (t : ℝ) := ∑ v, step (q v) t
lemma intlev (q : V → ℝ) : IntervalIntegrable (levels q) volume 0 1 := by
  have h : Antitone (levels q) := fun _ _ ht => Finset.sum_le_sum fun v _ => anti (q v) ht
  exact h.intervalIntegrable
lemma total (q : V → ℝ) (hq : ∀ v, q v ∈ Set.Icc (0:ℝ) 1) :
    (∫ t in (0:ℝ)..1, levels q t) = ∑ v, q v := by
  unfold levels
  rw [integral_finsetSum (f:=fun v => step (q v)) (fun v _ => (anti (q v)).intervalIntegrable)]
  exact Finset.sum_congr rfl fun v _ => area (hq v).1 (hq v).2
lemma weighted (q z : V → ℝ) (α c : ℝ)
    (hq : ∀ v, q v ∈ Set.Icc (0:ℝ) 1) (hz : ∀ v, z v ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ t : ℝ, 0 ≤ t → levels q t ≤ α ∧ c*levels q t ≤ levels z t) :
    (∑ v, q v) ≤ α ∧ c*(∑ v, q v) ≤ ∑ v, z v := by
  rw [← total q hq, ← total z hz, ← intervalIntegral.integral_const_mul]
  constructor
  · have hh := integral_mono_on zero_le_one (intlev q)
      (intervalIntegrable_const (c:=α)) (fun t ht => (h t ht.1).1)
    simpa using hh
  · exact integral_mono_on zero_le_one ((intlev q).const_mul c)
      (intlev z) fun t ht => (h t ht.1).2
end
end Layer
