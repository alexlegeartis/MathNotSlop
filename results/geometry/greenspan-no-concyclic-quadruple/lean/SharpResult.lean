import Sharp
import Relations
import Mathlib.Tactic.FinCases
open scoped BigOperators
namespace Greenspan
noncomputable section
lemma sharp_three {b : ℝ} (hb : 1/3 < b) (hb1 : b < 1) :
    ∃ z : Fin 3 → ℂ, Function.Injective z ∧ (∀ i, ‖z i‖=1) ∧
      Collinear ℝ (Set.range (fun i => G b (z i))) := by
  obtain ⟨c,s,hc,hc1,hs,hunit,he⟩ := sharp_coords hb hb1
  let z : Fin 3 → ℂ := ![⟨s,c⟩,⟨-s,c⟩,Complex.I]
  refine ⟨z,?_,?_,?_⟩
  · intro i j h
    have hh := congrArg Complex.re h
    fin_cases i <;> fin_cases j <;> simp [z] at hh ⊢ <;> linarith
  · intro i
    fin_cases i
    · change ‖(⟨s,c⟩:ℂ)‖=1
      have hh := Complex.sq_norm (⟨s,c⟩:ℂ)
      rw [Complex.normSq_apply] at hh
      change ‖(⟨s,c⟩:ℂ)‖^2=s*s+c*c at hh
      nlinarith [norm_nonneg (⟨s,c⟩:ℂ)]
    · change ‖(⟨-s,c⟩:ℂ)‖=1
      have hh := Complex.sq_norm (⟨-s,c⟩:ℂ)
      rw [Complex.normSq_apply] at hh
      change ‖(⟨-s,c⟩:ℂ)‖^2=(-s)*(-s)+c*c at hh
      nlinarith [norm_nonneg (⟨-s,c⟩:ℂ)]
    · simpa [z] using Complex.norm_I
  · apply (collinear_iff_dep _).2
    let w : Fin 3 → ℝ := ![1,1,-2]
    refine ⟨w,⟨?_,?_⟩,?_⟩
    · rw [Fin.sum_univ_three]
      change (1:ℝ)+1+(-2)=0
      norm_num
    · rw [Fin.sum_univ_three]
      simp only [w,z,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
        one_smul,Matrix.head_cons,Matrix.tail_cons]
      rw [sharp_mid (by linarith : 0 < b) hc he]
      module
    · intro hn
      have hh := congrFun hn 0
      norm_num [w] at hh
end
end Greenspan
