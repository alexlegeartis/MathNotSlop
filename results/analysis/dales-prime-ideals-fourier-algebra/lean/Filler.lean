import Growth
import Mathlib.Data.Countable.Defs
open Set Filter Topology
namespace Dales
noncomputable section
open scoped Classical
variable {Γ B : Type*} [AddCommGroup Γ] [Countable Γ]
  [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
theorem filler (D : Data Γ B) (S : Set Γ) :
    ∃ r : B, r∈D.A ∧ (∀ γ∈S,D.ev r γ=0) ∧
      ∀ γ∉S, ∃ t : ℝ, 0<t ∧ D.ev r γ=(t:ℂ) := by
  obtain ⟨e,he⟩ := exists_surjective_nat Γ
  let i : Γ → ℕ := fun γ => (he γ).choose
  have hi (γ : Γ) : e (i γ)=γ := (he γ).choose_spec
  let f : ℕ → B := fun n => if i (e n)=n ∧ e n∉S then (epsilon n:ℂ) • D.single (e n) else 0
  have hf : Summable f := eps_sum.of_norm_bounded fun n => by
    unfold f
    split_ifs with h
    · rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (eps_pos n)]
      exact mul_le_of_le_one_right (eps_pos n).le (D.single_norm (e n))
    · simpa using (eps_pos n).le
  have hm (n : ℕ) : f n∈D.A := by
    unfold f
    split_ifs
    · rw [Algebra.smul_def]; exact D.A.mul_mem_left _ (D.single_mem _)
    · exact D.A.zero_mem
  have E (γ : Γ) (n : ℕ) :
      D.ev (f n) γ = if n=i γ ∧ γ∉S then (epsilon n:ℂ) else 0 := by
    by_cases h : n=i γ ∧ γ∉S
    all_goals unfold f
    · have hEq : e n=γ := by rw [h.1,hi]
      have hF : i (e n)=n ∧ e n∉S := ⟨by rw [hEq,← h.1],by simpa only [hEq] using h.2⟩
      rw [if_pos hF,if_pos h,ev_smul,D.single_ev,if_pos hEq,mul_one]
    · rw [if_neg h]
      by_cases hF : i (e n)=n ∧ e n∉S
      · have hne : e n≠γ := fun heq => h ⟨by simpa only [heq] using hF.1.symm, by simpa only [heq] using hF.2⟩
        rw [if_pos hF,ev_smul,D.single_ev,if_neg hne,mul_zero]
      · rw [if_neg hF,ev_zero]
  refine ⟨∑' n, f n,tsum_mem D hf hm,?_,?_⟩
  · intro γ hγ
    rw [ev_tsum D hf]
    simp [E,hγ]
  · intro γ hγ
    refine ⟨epsilon (i γ),eps_pos _,?_⟩
    rw [ev_tsum D hf]
    simp_rw [E]; simp only [hγ,and_true]
    rw [tsum_eq_single (i γ)]
    · simp
    · intro j hj
      simp [hj]
end
end Dales
