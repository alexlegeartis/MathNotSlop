import CounterDetails
import InvariantDetails
open scoped BigOperators ENNReal Topology Matrix
open MeasureTheory Filter Set Function Matrix Finset
namespace BS
noncomputable section
variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [MeasurableSpace Ω]

theorem rowSum_rowMass (P : Mat ι) (hP : MNN P) (w : Vec ι) (hw : simplex w) :
    dot w (P *ᵥ (fun _=>1))≤rowMass P := by
  unfold dot
  calc
    _ ≤ ∑ i,w i*rowMass P := by
      apply sum_le_sum; intro i _
      have h := norm_le_pi_norm (fun i=>∑ j,|P i j|) i
      rw [Real.norm_eq_abs,abs_of_nonneg (sum_nonneg fun j _=>abs_nonneg (P i j))] at h
      simp only [abs_of_nonneg (hP _ _)] at h
      change w i*(∑ j,P i j*1)≤w i*rowMass P
      simp only [mul_one]
      apply mul_le_mul_of_nonneg_left _ (hw.1 i)
      simpa only [rowMass,abs_of_nonneg (hP _ _)] using h
    _ = _ := by rw [← sum_mul,hw.2,one_mul]

theorem dual_prod_row_bound (T : Ω→Ω) (B : Ω→Mat ι) (w : Ω→Vec ι) (r : Ω→ℝ)
    (hB : ∀ω,MNN (B ω)) (ω : Ω)
    (h : ∀j : ℕ,(B (T^[j] ω)).transpose *ᵥ w (T (T^[j] ω))=r (T^[j] ω) • w (T^[j] ω))
    (hw : ∀j : ℕ,simplex (w (T^[j] ω))) (n : ℕ) :
    rprod T r n ω≤rowMass (linProd T B n ω) := by
  have hdot := dot_mulVec (w (T^[n] ω)) (fun _=>1) (linProd T B n ω)
  rw [dual_product T B w r ω h n,dot_smul] at hdot
  have hs : dot (w ω) (fun _=>1)=1 := by simpa [dot] using (hw 0).2
  rw [hs,mul_one] at hdot
  rw [← hdot]
  exact rowSum_rowMass _ (lin_nn T B hB n ω) _ (hw n)

theorem mass_rate_to_row (P : ℕ→Mat ι) (h : ∀ᶠ n in atTop,0<rowMass (P n))
    (L : ℝ) (hm : Tendsto (fun n : ℕ=>Real.log (matrixMass (P n))/(n:ℝ)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ=>Real.log (rowMass (P n))/(n:ℝ)) atTop (𝓝 L) := by
  let d : ℝ := Fintype.card ι
  have hd : 0<d := by dsimp [d]; exact_mod_cast Fintype.card_pos
  have hN : Tendsto (fun n : ℕ=>Real.log d/(n:ℝ)) atTop (𝓝 0) := by
    have H : Tendsto (fun n : ℕ=>(n:ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x:=Real.log d) (f:=atTop)).mul H
  have hlower := hm.sub hN
  rw [sub_zero] at hlower
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hm
  · filter_upwards [h] with n hn
    have hb : 0<matrixMass (P n) := hn.trans_le (rowMass_le_matrixMass _)
    have H := Real.log_le_log hb (matrixMass_le_card_rowMass (P n))
    change Real.log (matrixMass (P n))≤Real.log (d*rowMass (P n)) at H
    rw [Real.log_mul hd.ne' hn.ne'] at H
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith : Real.log (matrixMass (P n))-Real.log d≤Real.log (rowMass (P n))) (by positivity)
  · filter_upwards [h] with n hn
    exact div_le_div_of_nonneg_right (Real.log_le_log hn (rowMass_le_matrixMass _)) (by positivity)

theorem ex_row_growth :
    ∀ᵐ e ∂detμ,Tendsto (fun n : ℕ=>Real.log (rowMass (linProd detT (fun ω=>exA ω 0) n e))/(n:ℝ)) atTop (𝓝 0) := by
  have hg := ex_growth
  unfold critGrowth at hg
  filter_upwards [hg] with e he
  cases e
  apply mass_rate_to_row _ _ 0 he
  apply Eventually.of_forall
  intro n
  let P := linProd detT (fun ω=>exA ω 0) n ()
  have h00 : P 0 0=1 := (ex_lin_entries n).1
  have hp : (1:ℝ)≤∑ j,|P 0 j| := by
    rw [← h00,← abs_of_nonneg (by rw [h00]; norm_num : 0≤P 0 0)]
    exact single_le_sum (fun j _=>abs_nonneg (P 0 j)) (mem_univ 0)
  have hh := norm_le_pi_norm (fun i=>∑ j,|P i j|) (0:Fin 2)
  rw [Real.norm_eq_abs,abs_of_nonneg (sum_nonneg fun j _=>abs_nonneg (P 0 j))] at hh
  exact lt_of_lt_of_le zero_lt_one (hp.trans hh)
end
end BS
