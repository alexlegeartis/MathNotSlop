import Base
import Mathlib.Algebra.Order.Floor.Ring
open Real
namespace ErdosGap
lemma strip_reduce (p : Polynomial ℝ) (z : ℂ) :
    ∃ w : ℂ, 0 ≤ w.re ∧ w.re ≤ π ∧ w.im = |z.im| ∧ ‖t p w‖ = ‖t p z‖ := by
  let k : ℤ := ⌊(z.re+π)/(2*π)⌋
  let u := z - ((k:ℝ)*(2*π):ℝ)
  have h2 := Real.two_pi_pos
  have h₁ : (k:ℝ)*(2*π) ≤ z.re+π := (le_div_iff₀ h2).mp (Int.floor_le _)
  have h₂ : z.re+π < ((k:ℝ)+1)*(2*π) := (div_lt_iff₀ h2).mp (Int.lt_floor_add_one _)
  have hu : -π ≤ u.re ∧ u.re ≤ π := by
    simp only [u,Complex.sub_re,Complex.ofReal_re]; constructor <;> linarith
  have hi : u.im = z.im := by simp [u]
  have he : t p u = t p z := by
    unfold t u
    push_cast
    rw [Complex.cos_sub_int_mul_two_pi]
  have hv : ∃ v : ℂ, 0 ≤ v.re ∧ v.re ≤ π ∧ |v.im| = |z.im| ∧ t p v = t p z := by
    rcases le_total 0 u.re with a|a
    · exact ⟨u,a,hu.2,congrArg abs hi,he⟩
    · refine ⟨-u,by simp [a],by rw [Complex.neg_re]; linarith [hu.1],by simp [hi],?_⟩
      simpa only [t,Complex.cos_neg] using he
  obtain ⟨v,h0,hπ,habs,hv⟩ := hv
  rcases le_total 0 v.im with a|a
  · exact ⟨v,h0,hπ,(abs_of_nonneg a).symm.trans habs,congrArg (fun x : ℂ => ‖x‖) hv⟩
  · refine ⟨star v,by simpa using h0,by simpa using hπ,?_,?_⟩
    · simpa using (abs_of_nonpos a).symm.trans habs
    · rw [t_norm_conj,hv]
end ErdosGap
