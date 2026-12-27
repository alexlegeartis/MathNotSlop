import Six
import Mathlib.Analysis.Convex.Measure
import Seven
open MeasureTheory Set
noncomputable section
namespace Soifer

lemma distinct_of_large {α : ℝ} {p : Fin 6 → Pt}
    (hα : 0 ≤ α) (h : Large α p) : Function.Injective p := by
  intro i j eq
  by_contra ne
  obtain ⟨k,hik,hjk⟩ : ∃ k : Fin 6, i ≠ k ∧ j ≠ k := by
    by_cases e : i ≠ 0 ∧ j ≠ 0
    · exact ⟨0,e⟩
    by_cases f : i ≠ 1 ∧ j ≠ 1
    · exact ⟨1,f⟩
    exact ⟨2,by omega⟩
  have hh := h.any ne hik hjk
  rw [eq] at hh
  simp [br,det] at hh
  linarith

/-- Every smaller positive candidate for the minimum fails on a
restriction of the same six-point witness. -/
lemma below_seven {K : Set Pt} {α : ℝ} (ha : 0 ≤ α) {p : Fin 6 → Pt}
    (hp : ∀ i, p i ∈ K) (h : Large α p) {n : ℕ} (hn : n < 7) :
    ¬Forces K α n := by
  intro forces
  have le : n ≤ 6 := by omega
  let e : Fin n → Fin 6 := Fin.castLE le
  have mono : StrictMono e := fun _ _ hij => hij
  obtain ⟨i,j,k,hi,hj,harea⟩ :=
    forces (p ∘ e) ((distinct_of_large ha h).comp mono.injective) (fun _ => hp _)
  change |br (p (e i)) (p (e j)) (p (e k))|/2 ≤ α at harea
  linarith [h _ _ _ (mono hi) (mono hj)]

/-- Inclusive endpoint on both sides of an explicit uniform interval.
A collinear triple has area zero. Points may lie on the boundary. -/
theorem body_seven (α : ℝ) (lo : 1/9 ≤ α) (hi : α ≤ 1/9 + 1/10000000000)
    (K : Set Pt) (H : Body K) (unit : volume K = 1) : Threshold K α 7 := by
  obtain ⟨p,hp,large⟩ := six H unit hi
  refine ⟨⟨by decide,?_⟩,?_⟩
  · intro q inj mem
    obtain ⟨i,j,k,hij,hjk,h⟩ := seven H unit q inj mem
    exact ⟨i,j,k,hij,hjk,h.trans lo⟩
  · intro n hn
    exact le_of_not_gt (fun lt => below_seven (by linarith : 0 ≤ α) hp large lt hn.2)

/-- Soifer's convention includes boundary points of every bounded
convex figure. No closedness or interior assumption is required. -/
theorem universal_seven (α : ℝ) (lo : 1/9 ≤ α) (hi : α ≤ 1/9 + 1/10000000000)
    (K : Set Pt) (bd : Bornology.IsBounded K) (cv : Convex ℝ K) (unit : volume K = 1) :
    Threshold (closure K) α 7 := by
  have v : volume (closure K) ≤ volume (interior K) := by
    rw [closure_eq_interior_union_frontier]
    exact (measure_union_le _ _).trans (by rw [cv.addHaar_frontier volume,add_zero])
  have eq : volume (closure K) = 1 :=
    le_antisymm (v.trans ((measure_mono interior_subset).trans_eq unit))
      (unit.symm.trans_le (measure_mono subset_closure))
  have full : (interior K).Nonempty :=
    nonempty_of_measure_ne_zero ((show 0 < volume (interior K) from
      (show 0 < volume (closure K) by rw [eq]; exact zero_lt_one).trans_le v).ne')
  exact body_seven α lo hi (closure K)
    ⟨bd.isCompact_closure,cv.closure,full.mono (interior_mono subset_closure)⟩ eq

/-- Erdős's Problem 10.5 in Soifer. A single α and integer n work for every body. -/
theorem problem_10_5 :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ n : ℕ,
      ∀ K : Set Pt, Bornology.IsBounded K → Convex ℝ K → volume K = 1 → Threshold (closure K) α n :=
  ⟨1/9,by norm_num,by norm_num,7,universal_seven _ le_rfl (by norm_num)⟩

#print axioms six
#print axioms seven
#print axioms universal_seven
#print axioms problem_10_5
end Soifer
