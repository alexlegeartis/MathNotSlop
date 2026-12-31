import SmoothPlateau
import Mathlib.MeasureTheory.Measure.Dirac
open scoped BigOperators ENNReal Topology Matrix
open MeasureTheory Filter Set Function Matrix Finset
namespace BS
noncomputable section
abbrev V2 := Vec (Fin 2)
abbrev M2 := Mat (Fin 2)
def detμ : Measure Unit := Measure.dirac ()
instance : IsProbabilityMeasure detμ := by unfold detμ; infer_instance
def detT : Unit ≃ᵐ Unit := MeasurableEquiv.refl Unit
def exA (_ : Unit) (x : V2) : M2 := fun i j =>
  if i=0 then (if j=0 then plateauA (x 0) else 1/(1+x 1))
  else (if j=0 then 0 else 1/(2*(1+x 1)))
theorem ex00 (e : Unit) (x : V2) : exA e x 0 0=plateauA (x 0) := by simp [exA]
theorem ex01 (e : Unit) (x : V2) : exA e x 0 1=1/(1+x 1) := by simp [exA]
theorem ex10 (e : Unit) (x : V2) : exA e x 1 0=0 := by simp [exA]
theorem ex11 (e : Unit) (x : V2) : exA e x 1 1=1/(2*(1+x 1)) := by simp [exA]
theorem exA_nn (e : Unit) (x : V2) (hx : NN x) : MNN (exA e x) := by
  intro i j
  have hp := hx 1
  fin_cases i <;> fin_cases j <;> norm_num [exA]
  all_goals first | exact plateauA_nonneg _ | positivity
theorem ex_pop0 (e : Unit) (x : V2) :
    pop exA e x 0=plateauG (x 0)+x 1/(1+x 1) := by
  change (∑j : Fin 2,exA e x 0 j*x j)=_
  rw [Fin.sum_univ_two,ex00,ex01,plateauA_times]
  ring
theorem ex_pop1 (e : Unit) (x : V2) :
    pop exA e x 1=x 1/(2*(1+x 1)) := by
  change (∑j : Fin 2,exA e x 1 j*x j)=_
  rw [Fin.sum_univ_two,ex10,ex11]
  ring
theorem detT_preserving : MeasurePreserving detT detμ detμ :=
  MeasurePreserving.id _
theorem detT_ergodic : ErgodicOn detμ detT := by
  intro s hs hi
  by_cases h : ()∈s
  · right
    have he : s=univ := by ext x; cases x; simp [h]
    simp [he]
  · left
    have he : s=∅ := by ext x; cases x; simp [h]
    simp [he]
theorem ex_positive_first (n : ℕ) : 1≤traj detT exA n () (fun _=>1) 0 := by
  induction n with
  | zero=>norm_num [traj]
  | succ n ih =>
    rw [traj_tail,ex_pop0]
    have hn := traj_nn detT exA exA_nn n () (fun _=>1) (fun _=>by norm_num)
    have hG := plateauG_ge_one ih
    have hp : 0≤(traj detT exA n () (fun _=>1)) 1 := hn 1
    have hdiv : 0≤(traj detT exA n () (fun _=>1)) 1/(1+(traj detT exA n () (fun _=>1)) 1) := by positivity
    linarith
/-- Exact linearized matrix products, much stronger than a spectral radius
calculation; no implicit eigenvalue convention. -/
theorem ex_lin_entries (n : ℕ) :
    let P:=linProd detT (fun ω=>exA ω 0) n ()
    P 0 0=1 ∧ P 0 1=2*(1-(1/2:ℝ)^n) ∧ P 1 0=0 ∧ P 1 1=(1/2:ℝ)^n := by
  induction n with
  | zero => norm_num [linProd,Matrix.one_apply]
  | succ n ih =>
    dsimp only at ih ⊢
    obtain ⟨h00,h01,h10,h11⟩ := ih
    have he : detT ()=() := rfl
    simp only [linProd,he,Matrix.mul_apply,Fin.sum_univ_two,ex00,ex01,ex10,ex11,Pi.zero_apply,
      plateauA,if_pos (by norm_num : (0:ℝ)≤1),add_zero]
    rw [h00,h01,h10,h11]
    simp only [pow_succ]
    constructor
    · norm_num
    constructor
    · ring
    constructor
    · norm_num
    · ring
theorem ex_mass_formula (n : ℕ) :
    matrixMass (linProd detT (fun ω=>exA ω 0) n ())=3-(1/2:ℝ)^n := by
  obtain ⟨h00,h01,h10,h11⟩ := ex_lin_entries n
  have hq : 0≤(1/2:ℝ)^n := by positivity
  have hq1 : (1/2:ℝ)^n≤1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold matrixMass
  simp only [Fin.sum_univ_two,h00,h01,h10,h11,abs_one,abs_zero,abs_of_nonneg hq]
  rw [abs_of_nonneg (by linarith : 0≤2*(1-(1/2:ℝ)^n))]
  ring
theorem ex_growth : critGrowth detμ detT (fun ω=>exA ω 0) := by
  apply Eventually.of_forall
  intro e; cases e
  have hN : Tendsto (fun n : ℕ=>((n:ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hb : Tendsto (fun n : ℕ=>Real.log 3/(n:ℝ)) atTop (𝓝 0) := by
    have h := tendsto_const_nhds (x:=Real.log 3) (f:=atTop).mul hN
    simpa [div_eq_mul_inv] using h
  apply squeeze_zero' _ _ hb
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    rw [ex_mass_formula]
    have hq : (1/2:ℝ)^n≤1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hl := Real.log_nonneg (show 1≤3-(1/2:ℝ)^n by linarith)
    positivity
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    rw [ex_mass_formula]
    have hq : 0≤(1/2:ℝ)^n := by positivity
    have hq1 : (1/2:ℝ)^n≤1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith) (by linarith)) (by positivity)
theorem ex_not_primitive : ¬A3 detμ detT exA := by
  rintro ⟨N,hN,h⟩
  have he : ∀ᵐ e ∂detμ,False := by
    filter_upwards [h] with e he
    cases e
    have hp := he N le_rfl 0 nn_zero
    rw [nonlinear_zero] at hp
    have hh := hp 1 0
    have h0 := (ex_lin_entries N).2.2.1
    rw [h0] at hh
    exact (lt_irrefl _ hh)
  have hμ0 : detμ=0 := by simpa using he
  have heq := congrArg (fun m : Measure Unit=>m univ) hμ0
  simp at heq
theorem ex_not_extinct : ¬TendstoInMeasure detμ (fun n : ℕ=>fun ω=>traj detT exA n ω (fun _=>1)) atTop 0 := by
  intro h
  have he := (tendstoInMeasure_iff_dist.mp h) 1 (by norm_num)
  have heq : ∀ n : ℕ,{e : Unit | (1:ℝ)≤dist (traj detT exA n e (fun _=>1)) 0}=univ := by
    intro n
    ext e
    cases e
    simp only [mem_setOf_eq,dist_eq_norm,sub_zero,mem_univ,iff_true]
    have hh := norm_le_pi_norm (traj detT exA n () (fun _=>1)) (0:Fin 2)
    have hp := ex_positive_first n
    rw [Real.norm_eq_abs,abs_of_nonneg (by linarith)] at hh
    exact hp.trans hh
  change Tendsto (fun n : ℕ=>detμ {e : Unit | (1:ℝ)≤dist (traj detT exA n e (fun _=>1)) (0:V2)}) atTop (𝓝 0) at he
  simp only [heq,measure_univ] at he
  have h1 : Tendsto (fun _ : ℕ => (1:ℝ≥0∞)) atTop (𝓝 1) := tendsto_const_nhds
  exact one_ne_zero (tendsto_nhds_unique h1 he)
end
end BS
