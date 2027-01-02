import CondStep
import Mathlib.Probability.Process.Adapted
open MeasureTheory Filter Finset
namespace CMVW
noncomputable section
def history := Filtration.natural (fun n ω => X ω n)
  (fun n => (X_meas n).stronglyMeasurable)
lemma history_le (n : ℕ) : history n ≤ F n := by
  unfold history Filtration.natural
  exact iSup₂_le fun j hj => (X_F j).comap_le.trans (F.mono hj)
lemma history_X {j n : ℕ} (h : j ≤ n) : Measurable[history n] (fun ω => X ω j) := by
  have t : MeasurableSpace.comap (fun ω => X ω j) inferInstance ≤ history n := by
    unfold history Filtration.natural
    exact le_iSup₂_of_le j h le_rfl
  exact measurable_iff_comap_le.mpr t
lemma history_G (n : ℕ) : Measurable[history n] (fun ω => G ω n) := by
  simp_rw [G_mean]
  exact (Finset.measurable_fun_sum _ (fun i hi =>
    history_X (Nat.le_of_lt_succ (mem_range.mp hi)))).div_const _
lemma history_Y (n : ℕ) : Measurable[history n] (fun ω => Y ω n) := by
  simp_rw [Y_eq]
  exact (history_X le_rfl).sub (history_G n)
lemma hist_avg (n : ℕ) (f : Fin 4 → Ω → ℝ)
    (hf : ∀ i, Measurable[history n] (f i)) (hi : ∀ i, Integrable (f i) μ) :
    μ[(fun ω => f (ω n) ω) | history n] =ᵐ[μ] fun ω => avg (fun i => f i ω) := by
  have h := cond_step n f (fun i => ((hf i).mono (history_le n) le_rfl).stronglyMeasurable) hi
  have g : Measurable[history n] (fun ω => avg (fun i => f i ω)) := by
    unfold avg
    exact (Finset.measurable_fun_sum _ (fun i _ => hf i)).div_const _
  have gi : Integrable (fun ω => avg (fun i => f i ω)) μ := integrable_condExp.congr h
  refine (condExp_condExp_of_le (history_le n) (F.le n)).symm.trans ?_
  refine (condExp_congr_ae h).trans ?_
  rw [condExp_of_stronglyMeasurable (history.le n) g.stronglyMeasurable gi]
def law (x g : ℝ) (A : Set ℝ) := avg (fun i => A.indicator (fun _ => (1:ℝ)) (step (x-g) i))
lemma hist_law (n : ℕ) (A : Set ℝ) (hA : MeasurableSet A) :
    μ[(fun ω => A.indicator (fun _ => (1:ℝ)) (delta ω n)) | history n] =ᵐ[μ]
      fun ω => law (X ω n) (G ω n) A := by
  let f : Fin 4 → Ω → ℝ := fun i ω => A.indicator (fun _ => (1:ℝ)) (step (Y ω n) i)
  have h (i) : Measurable[history n] (f i) :=
    (measurable_const.indicator hA).comp (@step_meas Ω (history n) _ _ (history_Y n) measurable_const)
  have hi (i) : Integrable (f i) μ := by
    apply integrable_bounded ((h i).mono (history.le n) le_rfl) 1
    intro ω
    by_cases e : step (Y ω n) i ∈ A <;> simp [f,e]
  have r := hist_avg n f h hi
  unfold law
  simp_rw [← Y_eq]
  exact r
lemma hist_drift (n : ℕ) :
    μ[(fun ω => delta ω n) | history n] =ᵐ[μ] fun ω => avg (step (Y ω n)) := by
  apply hist_avg n (fun i ω => step (Y ω n) i)
  · exact fun i => @step_meas Ω (history n) _ _ (history_Y n) measurable_const
  · exact fun i => integrable_bounded (step_meas (Y_meas n) measurable_const) 1
      (fun ω => (step_abs _ _).le)
lemma hist_second (n : ℕ) :
    μ[(fun ω => delta ω n ^ 2) | history n] =ᵐ[μ] fun _ => (1:ℝ) := by
  have e : (fun ω => delta ω n ^ 2) = fun _ : Ω => (1:ℝ) := by
    funext ω; rw [← sq_abs,delta_abs,one_pow]
  rw [e,condExp_of_stronglyMeasurable (history.le n) stronglyMeasurable_const (integrable_const _)]
lemma drift_far (y : ℝ) (h : 200 < |y|) : avg (step y) = (-1/2)*y/|y| := by
  rw [delta_mean]
  unfold K
  rcases lt_abs.mp h with p|p
  · rw [if_neg (by linarith : ¬y<200),if_pos p,abs_of_pos (by linarith)]
    field_simp
  · rw [if_pos (by linarith : y<200),abs_of_neg (by linarith)]
    field_simp
    exact (div_self (by linarith : y≠0)).symm
end
end CMVW
namespace CMVW
lemma elliptic (x g d : ℝ) (hd : |d| = 1) :
    1/4 ≤ law x g {δ | d*δ ≥ 1/4} := by
  let A := {δ : ℝ | d*δ ≥ 1/4}
  let f := fun i : Fin 4 => A.indicator (fun _ => (1:ℝ)) (step (x-g) i)
  have q (i) : 0 ≤ f i := by
    by_cases h : step (x-g) i ∈ A <;> simp [f,h]
  have e : ∃ i, f i = 1 := by
    rcases eq_or_eq_neg_of_abs_eq (show |d|=|(1:ℝ)| by simpa using hd) with p|p
    · refine ⟨0,?_⟩
      have b : step (x-g) 0 = 1 := by
        by_cases a : x-g<K <;> by_cases c : K<x-g <;> norm_num [step,a,c]
      norm_num [f,b,A,p,Set.indicator]
    · refine ⟨3,?_⟩
      have b : step (x-g) 3 = -1 := by
        by_cases a : x-g<K <;> by_cases c : K<x-g <;> norm_num [step,a,c]
      norm_num [f,b,A,p,Set.indicator]
  obtain ⟨i,hi⟩ := e
  change (1:ℝ)/4 ≤ (∑ j, f j)/4
  exact div_le_div_of_nonneg_right (hi ▸ Finset.single_le_sum
    (f:=f) (fun j _ => q j) (Finset.mem_univ i)) (by norm_num)
end CMVW
