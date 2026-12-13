import PositiveOffset

open scoped BigOperators
namespace ErdosMultiplicity
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000

theorem finite_late_marks_bound (D L a P H : ℕ) (hL : 0<L) (hLT : L∣D.factorial)
    (hH : 0<H) (hHD : H≤D)
    (ha : ∀ p∈L.primeFactors, p≤P → p^(L.factorization p)∣a) :
    let T := D.factorial
    let U := (Finset.range T).filter fun y => y ≡ a [MOD L]
    (∑ j ∈ Finset.Ico H D, (∑ y∈U, (divisorProfile D (y+T-(j+1)):ℝ)^2) / ((j:ℝ)+1)^2) ≤
      (U.card:ℝ)*fullMomentConstant L P*(2/Real.sqrt H) := by
  let T := D.factorial
  let U := (Finset.range T).filter fun y => y ≡ a [MOD L]
  let C := fullMomentConstant L P
  have hLr : (0:ℝ)<L := by exact_mod_cast hL
  have hCr : 0≤C := by unfold C fullMomentConstant auxMomentConstant; positivity
  have hU : (U.card:ℝ)*(L:ℝ)=T := by
    have H' := residue_card_exact L a (T/L) hL
    rw [Nat.mul_div_cancel' hLT] at H'
    exact_mod_cast (show U.card * L=T by rw [H',Nat.div_mul_cancel hLT])
  have he (j : ℕ) (hj : j∈Finset.Ico H D) :
      (∑ y∈U, (divisorProfile D (y+T-(j+1)):ℝ)^2) ≤ (U.card:ℝ)*C*Real.sqrt ((j:ℝ)+1) := by
    have hjD : j+1≤D := (Finset.mem_Ico.mp hj).2
    have hJ := conditional_cut_moment_uniform D L a (j+1) P hL hLT (by omega)
      (hjD.trans (Nat.self_le_factorial D)) ha
    apply (mul_le_mul_iff_right₀ hLr).mp
    rw [show (L:ℝ)*((U.card:ℝ)*C*Real.sqrt ((j:ℝ)+1))=T*(C*Real.sqrt ((j:ℝ)+1)) by rw [←hU]; ring]
    have K : (L:ℝ)*(∑ y∈U,(divisorProfile D (y+T-(j+1)):ℝ)^2) ≤
      (T:ℝ)*(C*Real.sqrt (((j+1:ℕ):ℝ))) := hJ
    simpa [mul_comm (L:ℝ),Nat.cast_succ] using K
  have ht : (∑ j∈Finset.Ico H D, Real.sqrt ((j:ℝ)+1)/((j:ℝ)+1)^2) ≤ 2/Real.sqrt H := by
    rw [Finset.sum_Ico_eq_sum_range]
    have Hs := finite_sqrt_offset_tail H (D-H) hH
    have Hss : (∑ t∈Finset.range (D-H), Real.sqrt ((H:ℝ)+(t:ℝ)+1)/((H:ℝ)+(t:ℝ)+1)^2)
        ≤ 2/Real.sqrt H := by
      have hh : 0≤1/Real.sqrt ((H:ℝ)+((D-H:ℕ):ℝ)) := by positivity
      rw [show (2:ℝ)/Real.sqrt H = 2*(1/Real.sqrt H) by ring]
      linarith
    simpa [Nat.cast_add,add_comm,add_assoc,add_left_comm] using Hss
  change _ ≤ (U.card:ℝ)*C*(2/Real.sqrt H)
  calc
    _ ≤ ∑ j ∈ Finset.Ico H D, (U.card:ℝ)*C*(Real.sqrt ((j:ℝ)+1)/((j:ℝ)+1)^2) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [←mul_div_assoc]
      exact div_le_div_of_nonneg_right (he j hj) (by positivity)
    _ = (U.card:ℝ)*C*(∑ j∈Finset.Ico H D, Real.sqrt ((j:ℝ)+1)/((j:ℝ)+1)^2) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (by positivity)

#print axioms finite_late_marks_bound
end ErdosMultiplicity
