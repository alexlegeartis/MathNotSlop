import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Tactic.Linarith
open MeasureTheory Set
open scoped ENNReal
namespace Branch
variable (ν : Measure ℝ) [IsProbabilityMeasure ν] {a : ℝ} {p : ℝ≥0∞}
lemma extend_tail (h : ∀ q : ℚ, p*ν (Ioi (q:ℝ)) ≤ ν (Ioi ((q:ℝ)+a))) (t : ℝ) :
    p*ν (Ioi t) ≤ ν (Ioi (t+a)) := by
  let J := {q : ℚ | t < (q:ℝ)}
  have eq : Ioi t = ⋃ q ∈ J, Ioi (q:ℝ) := by
    ext x
    simp only [mem_Ioi,mem_iUnion,exists_prop]
    exact ⟨fun hx => exists_rat_btwn hx, fun ⟨q,hq,hx⟩ => lt_trans hq hx⟩
  have dir : DirectedOn (fun i j : ℚ => Ioi (i:ℝ) ⊆ Ioi (j:ℝ)) J := by
    intro i hi j hj
    rcases le_total i j with hle|hle
    · exact ⟨i,hi,Subset.rfl,Ioi_subset_Ioi (by exact_mod_cast hle)⟩
    · exact ⟨j,hj,Ioi_subset_Ioi (by exact_mod_cast hle),Subset.rfl⟩
  rw [eq,measure_biUnion_eq_iSup (s:=fun q : ℚ => Ioi (q:ℝ)) (to_countable J) dir,
    ENNReal.mul_iSup]
  refine iSup_le fun q => ?_
  rw [ENNReal.mul_iSup]
  exact iSup_le fun hq => (h q).trans (measure_mono
    (Ioi_subset_Ioi (add_le_add (le_of_lt (show t < (q:ℝ) from hq)) le_rfl)))

lemma all_tail_pos (ha : 0 < a) (hp : 0 < p)
    (h : ∀ t : ℝ, p*ν (Ioi t) ≤ ν (Ioi (t+a))) (t : ℝ) : 0 < ν (Ioi t) := by
  have init : ∃ x : ℝ, 0 < ν (Ioi x) := by
    by_contra! hn
    have eq : (⋃ n : ℕ, Ioi (-(n:ℝ))) = univ := by
      apply eq_univ_of_forall
      intro x
      obtain ⟨n,hnx⟩ := exists_nat_gt (-x)
      exact mem_iUnion.mpr ⟨n,show -(n:ℝ) < x by linarith⟩
    have hz : ν (⋃ n : ℕ, Ioi (-(n:ℝ))) = 0 := measure_iUnion_null (fun n : ℕ => (hn (-(n:ℝ))).antisymm bot_le)
    rw [eq,measure_univ] at hz
    exact one_ne_zero hz
  obtain ⟨x,hx⟩ := init
  have hi (n : ℕ) : 0 < ν (Ioi (x+n*a)) := by
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
      exact (ENNReal.mul_pos hp.ne' ih.ne').trans_le (h _)
  obtain ⟨n,hn⟩ := exists_nat_gt ((t-x)/a)
  have hh := (div_lt_iff₀ ha).mp hn
  exact (hi n).trans_le (measure_mono (Ioi_subset_Ioi (by linarith)))
lemma tail_interval (ha : 0 < a) (hp : p ≤ 1)
    (h : ∀ t : ℝ, p*ν (Ioi t) ≤ ν (Ioi (t+a))) (t : ℝ) :
    ν (Ioc t (t+a)) ≤ 1-p := by
  rw [← Ioi_sdiff_Ioi,measure_sdiff (Ioi_subset_Ioi (by linarith : t ≤ t+a))
    measurableSet_Ioi.nullMeasurableSet (measure_ne_top ν _)]
  calc
    _ ≤ ν (Ioi t) - p*ν (Ioi t) := tsub_le_tsub_left (h t) _
    _ = (1-p)*ν (Ioi t) := by rw [ENNReal.sub_mul (fun _ _ => measure_ne_top ν _),one_mul]
    _ ≤ 1-p := by
      calc _ ≤ (1-p)*1 := by gcongr; exact prob_le_one
           _ = _ := mul_one _
lemma not_dirac (h : ∀ t : ℝ, 0 < ν (Ioi t)) (x : ℝ) : ν ≠ Measure.dirac x := by
  intro e
  have hh := h x
  rw [e,Measure.dirac_apply' _ measurableSet_Ioi] at hh
  simpa using hh
end Branch
