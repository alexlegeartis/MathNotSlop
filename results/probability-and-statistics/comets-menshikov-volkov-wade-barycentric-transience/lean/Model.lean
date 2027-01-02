import Base
namespace CMVW
open Finset
noncomputable section
abbrev Ω := ℕ → Fin 4
def Y (ω : Ω) : ℕ → ℝ
  | 0 => 0
  | n+1 => next (n+1) (Y ω n) (step (Y ω n) (ω n))
def delta (ω : Ω) (n : ℕ) : ℝ := step (Y ω n) (ω n)
def X (ω : Ω) : ℕ → ℝ
  | 0 => 0
  | n+1 => X ω n + delta ω n
def G (ω : Ω) (n : ℕ) : ℝ := X ω n - Y ω n
lemma Y_zero (ω : Ω) : Y ω 0=0 := rfl
lemma X_zero (ω : Ω) : X ω 0=0 := rfl
lemma G_zero (ω : Ω) : G ω 0=0 := by simp [G,X_zero,Y_zero]
lemma Y_succ (ω : Ω) (n : ℕ) : Y ω (n+1)=next (n+1) (Y ω n) (delta ω n) := rfl
lemma X_succ (ω : Ω) (n : ℕ) : X ω (n+1)=X ω n+delta ω n := rfl
lemma Y_eq (ω : Ω) (n : ℕ) : Y ω n=X ω n-G ω n := by unfold G; ring
lemma delta_cases (ω : Ω) (n : ℕ) : delta ω n=1 ∨ delta ω n= -1 := step_cases _ _
lemma delta_abs (ω : Ω) (n : ℕ) : |delta ω n|=1 := step_abs _ _
lemma delta_moment2 (ω : Ω) (n : ℕ) : delta ω n^2=1 := step_sq _ _
lemma X_nn (ω : Ω) (n : ℕ) : |X ω (n+1)-X ω n|=1 := by rw [X_succ,add_sub_cancel_left,delta_abs]
lemma X_integral (ω : Ω) (n : ℕ) : ∃ z : ℤ, X ω n=z := by
  induction n with
  | zero => exact ⟨0,by simp [X_zero]⟩
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih
    rcases delta_cases ω n with h|h
    · exact ⟨z+1,by rw [X_succ,hz,h]; norm_num⟩
    · exact ⟨z-1,by rw [X_succ,hz,h]; push_cast; ring⟩
lemma Y_bound (ω : Ω) (n : ℕ) : |Y ω n| ≤ (n:ℝ)/2 := by
  induction n with
  | zero => simp [Y_zero]
  | succ n ih =>
    rw [Y_succ,next,Nat.cast_succ,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((n:ℝ)+1)/((n:ℝ)+1+1))]
    calc
      ((n:ℝ)+1)/((n:ℝ)+1+1)*|Y ω n+delta ω n|
          ≤ ((n:ℝ)+1)/((n:ℝ)+1+1)*(|Y ω n|+|delta ω n|) :=
            mul_le_mul_of_nonneg_left (abs_add_le ..) (by positivity)
      _ ≤ ((n:ℝ)+1)/((n:ℝ)+1+1)*((n:ℝ)/2+1) := by
            rw [delta_abs]; exact mul_le_mul_of_nonneg_left (add_le_add ih le_rfl) (by positivity)
      _ = _ := by field_simp; ring
lemma X_bound (ω : Ω) (n : ℕ) : |X ω n|≤n := by
  induction n with
  | zero => simp [X_zero]
  | succ n ih =>
    rw [X_succ,Nat.cast_succ]
    exact (abs_add_le ..).trans (by rw [delta_abs]; linarith)
lemma G_succ (ω : Ω) (n : ℕ) : G ω (n+1)-G ω n=Y ω (n+1)/((n:ℝ)+1) := by
  rw [G,G,X_succ,Y_succ,next,Nat.cast_succ]
  field_simp <;> ring
lemma G_sum (ω : Ω) (n : ℕ) :
    ((n:ℝ)+1)*G ω n = ∑ i ∈ range (n+1), X ω i := by
  induction n with
  | zero => simp [G_zero,X_zero]
  | succ n ih =>
    rw [sum_range_succ,←ih,Nat.cast_succ]
    have h := (eq_div_iff (by positivity : ((n:ℝ)+1)≠0)).mp (G_succ ω n)
    rw [Y_eq] at h
    linarith only [h]
lemma G_mean (ω : Ω) (n : ℕ) : G ω n=(∑ i ∈ range (n+1), X ω i)/((n:ℝ)+1) := by
  apply (eq_div_iff (by positivity : ((n:ℝ)+1)≠0)).mpr
  rw [mul_comm,G_sum]
end
end CMVW
