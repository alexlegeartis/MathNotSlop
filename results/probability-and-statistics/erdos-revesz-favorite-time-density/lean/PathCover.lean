import Dynamics
import Cover
open Finset Set MeasureTheory
namespace ER

def startAt (f : Path) (t H : ℕ) : Prop :=
  ∃ h ∈ Finset.Icc 1 H, enters f t h

noncomputable def cap (f : Path) (t r : ℕ) : ℕ := by
  classical
  exact ((Finset.range r).filter (survive f t)).card

noncomputable def total (f : Path) (N H r : ℕ) : ℕ := by
  classical
  exact ∑ t ∈ Finset.Icc 1 N, if startAt f t H then cap f t r else 0

lemma path_cover (f : Path) (N H r : ℕ) (h : height f (N+1) ≤ H) :
    min (kappa f N) r ≤ total f N H r := by
  classical
  have hw : ∀ n, 0 < n → tie f (n+1) →
      ∃ t, 0 < t ∧ t ≤ n ∧ (∃ h : ℕ, enters f t h) ∧ survive f t (n-t) := by
    intro n hn ht
    obtain ⟨t,ht0,htn,he,hs⟩ := witness f n ht
    exact ⟨t,ht0,htn,⟨_,he⟩,hs⟩
  have B := cover (fun n => tie f (n+1)) (fun t => ∃ h : ℕ, enters f t h)
    (survive f) (fun _ _ _ hij => survive_anti f hij) hw N r
  refine B.trans ?_
  unfold total
  apply Finset.sum_le_sum
  intro t ht
  by_cases Ht : ∃ h : ℕ, enters f t h
  · obtain ⟨l,hl⟩ := Ht
    have hh : height f (t+1) = l := hl.2.1
    have ht0 : 0 < height f (t+1) := height_pos f (Nat.succ_pos t)
    have hH : height f (t+1) ≤ H :=
      (height_mono f (Nat.succ_le_succ (Finset.mem_Icc.mp ht).2)).trans h
    rw [hh] at ht0 hH
    have hS : startAt f t H := ⟨l,Finset.mem_Icc.mpr ⟨ht0,hH⟩,hl⟩
    simp [hS,cap,show ∃ h : ℕ, enters f t h from ⟨l,hl⟩]
  · simp [Ht]

lemma start_meas (t H : ℕ) : MeasurableSet {f : Path | startAt f t H} := by
  unfold startAt
  apply mExists; intro h
  exact (mConst (h ∈ Finset.Icc 1 H)).inter (enters_meas t h)

lemma survive_meas (t j : ℕ) : MeasurableSet {f : Path | survive f t j} := by
  unfold survive
  apply mAll; intro i
  by_cases H : 0 < i ∧ i ≤ j
  · simp only [H.1,H.2,true_implies]
    exact (measurableSet_eq_fun (measurable_pi_apply (t+i)) (measurable_pi_apply t)).compl
  · by_cases hi : 0 < i
    · have hJ : ¬ i ≤ j := fun hj => H ⟨hi,hj⟩
      simp [hi,hJ]
    · simp [hi]

lemma kappa_eq_sum (f : Path) (N : ℕ) :
    (kappa f N : ℝ) = ∑ t ∈ Finset.Icc 1 N, ({g : Path | tie g (t+1)}).indicator (1 : Path → ℝ) f := by
  classical
  simp [kappa,Set.indicator,Finset.sum_filter]

lemma total_eq_sum (f : Path) (N H r : ℕ) :
    (total f N H r : ℝ) =
      ∑ t ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range r,
        ({g : Path | startAt g t H} ∩ {g : Path | survive g t j}).indicator (1 : Path → ℝ) f := by
  classical
  unfold total
  push_cast
  apply Finset.sum_congr rfl
  intro t ht
  by_cases hs : startAt f t H
  · simp [hs,cap,Set.indicator,Finset.sum_filter]
  · simp [hs,Set.indicator]
end ER
