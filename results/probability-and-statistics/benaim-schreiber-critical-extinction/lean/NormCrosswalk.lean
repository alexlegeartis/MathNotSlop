import NaturalExtension
open scoped BigOperators ENNReal Topology Matrix
open MeasureTheory Filter Set Function Matrix Finset
namespace BS
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
/-- Actual maximum absolute row sum (the induced infinity norm in the
scientific note), as the sup norm of the finite vector of row sums. -/
def rowMass (P : Mat ι) : ℝ := ‖fun i=>∑ j,|P i j|‖
theorem matrixMass_nonneg (P : Mat ι) : 0≤matrixMass P :=
  sum_nonneg fun i _=>sum_nonneg fun j _=>abs_nonneg _
theorem rowMass_le_matrixMass (P : Mat ι) : rowMass P≤matrixMass P := by
  apply (pi_norm_le_iff_of_nonneg (matrixMass_nonneg P)).2
  intro i
  rw [Real.norm_eq_abs,abs_of_nonneg (sum_nonneg fun j _=>abs_nonneg (P i j))]
  exact single_le_sum (fun j _=>sum_nonneg fun k _=>abs_nonneg (P j k)) (mem_univ i)
theorem matrixMass_le_card_rowMass (P : Mat ι) : matrixMass P≤(Fintype.card ι:ℝ)*rowMass P := by
  unfold matrixMass
  calc
    _ ≤ ∑ i : ι,rowMass P := by
      apply sum_le_sum; intro i _
      have h := norm_le_pi_norm (fun i=>∑ j,|P i j|) i
      simpa only [Real.norm_eq_abs,abs_of_nonneg (sum_nonneg fun j _=>abs_nonneg (P i j)),rowMass] using h
    _ = _ := by simp
theorem rowMass_pos (P : Mat ι) (hP : MPP P) : 0<rowMass P := by
  let i : ι := Classical.choice inferInstance
  have hp : 0<∑ j,|P i j| := sum_pos' (fun j _=>abs_nonneg _) ⟨i,mem_univ _,abs_pos.mpr (ne_of_gt (hP i i))⟩
  have h := norm_le_pi_norm (fun i=>∑ j,|P i j|) i
  rw [Real.norm_eq_abs,abs_of_pos hp] at h
  exact hp.trans_le h

/-- Fixed multiplicative constants do not affect a logarithmic growth
limit. Nonzero eventual products are enough; no boundedness away from 0. -/
theorem log_rate_compare (a b : ℕ→ℝ) (C : ℝ) (hC : 0<C)
    (h : ∀ᶠ n in atTop,0<a n ∧ a n≤b n ∧ b n≤C*a n)
    (L : ℝ) (ha : Tendsto (fun n : ℕ=>Real.log (a n)/(n:ℝ)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ=>Real.log (b n)/(n:ℝ)) atTop (𝓝 L) := by
  have hN : Tendsto (fun n : ℕ=>Real.log C/(n:ℝ)) atTop (𝓝 0) := by
    have H : Tendsto (fun n : ℕ=>(n:ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x:=Real.log C) (f:=atTop)).mul H
  have hupper := ha.add hN
  rw [add_zero] at hupper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ha hupper
  · filter_upwards [h] with n hn
    exact div_le_div_of_nonneg_right (Real.log_le_log hn.1 hn.2.1) (by positivity)
  · filter_upwards [h] with n hn
    have hb : 0<b n := hn.1.trans_le hn.2.1
    have H := Real.log_le_log hb hn.2.2
    rw [Real.log_mul hC.ne' hn.1.ne'] at H
    rw [← add_div,add_comm]
    exact div_le_div_of_nonneg_right H (by positivity)

theorem row_rate_to_mass (P : ℕ→Mat ι) (h : ∀ᶠ n in atTop,MPP (P n))
    (L : ℝ) (hr : Tendsto (fun n : ℕ=>Real.log (rowMass (P n))/(n:ℝ)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ=>Real.log (matrixMass (P n))/(n:ℝ)) atTop (𝓝 L) := by
  apply log_rate_compare (fun n=>rowMass (P n)) _ (Fintype.card ι) (by exact_mod_cast Fintype.card_pos) _ L hr
  filter_upwards [h] with n hn
  exact ⟨rowMass_pos _ hn,rowMass_le_matrixMass _,matrixMass_le_card_rowMass _⟩

theorem row_critGrowthMap {Ξ : Type*} [MeasurableSpace Ξ] (ν : Measure Ξ) (S : Ξ→Ξ)
    (A : Ξ→Vec ι→Mat ι) (hA : A3Map ν S A)
    (hr : ∀ᵐ e ∂ν,Tendsto (fun n : ℕ=>Real.log (rowMass (linProd S (fun e=>A e 0) n e))/(n:ℝ)) atTop (𝓝 0)) :
    critGrowthMap ν S (fun e=>A e 0) := by
  obtain ⟨N,hN,h⟩ := hA
  filter_upwards [h,hr] with e he her
  apply row_rate_to_mass _ _ 0 her
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [← nonlinear_zero]
  exact he n hn 0 nn_zero
end
end BS
