import Asymptotic

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
open MeasureTheory Filter Real Set
open scoped Topology BigOperators ENNReal
namespace Pickands

lemma V_scaled_variance (E:KnownExp) (n:ℕ) (γ:ℝ):
    variance (expSample n) (fun x=>V n (couple γ x)/γ)=variance (gpSample n γ) (V n)/γ^2:=by
  rw [show (fun x:Sample n=>V n (couple γ x)/γ)=(fun x=>γ⁻¹*(V n∘couple γ) x)
    by funext x; simp [Function.comp_def,div_eq_mul_inv,mul_comm],
    variance_smul,variance_map (measurable_couple n γ) (V_meas n) (gp_coupling E n γ),
    div_eq_mul_inv,inv_pow,mul_comm]
lemma U_scaled_variance (E:KnownExp) (n:ℕ) (γ:ℝ):
    variance (expSample n) (fun x=>U n (couple γ x)/γ)=variance (gpSample n γ) (U n)/γ^2:=by
  rw [show (fun x:Sample n=>U n (couple γ x)/γ)=(fun x=>γ⁻¹*(U n∘couple γ) x)
    by funext x; simp [Function.comp_def,div_eq_mul_inv,mul_comm],
    variance_smul,variance_map (measurable_couple n γ) (U_meas n) (gp_coupling E n γ),
    div_eq_mul_inv,inv_pow,mul_comm]

theorem V_variance_limit (E:KnownExp) (C:KnownVarianceContinuity) {n:ℕ} (hn:3≤n):
    Tendsto (fun γ:ℝ=>variance (gpSample n γ) (V n)/γ^2) atTop
      (𝓝 (2*(2*(n:ℝ)-1)/(3*(n:ℝ)*((n:ℝ)-1)))):=by
  letI := E.sample_prob n
  have hL:∀ γ:ℝ,L2 (expSample n) (fun x=>V n (couple γ x)/γ):=by
    intro γ
    simpa [Function.comp_def,div_eq_mul_inv,mul_comm] using
      (V_coupled_L2 E n γ).smul (γ⁻¹)
  have hh:=C (expSample n) (fun γ x=>V n (couple γ x)/γ) (VLim n)
    (VLim_exact E hn).1 (Filter.Eventually.of_forall hL) (V_mse_limit E hn)
  rw [(VLim_exact E hn).2] at hh
  exact hh.congr' (Filter.Eventually.of_forall (V_scaled_variance E n))

theorem U_variance_limit (E:KnownExp) (C:KnownVarianceContinuity) {n:ℕ} (hn:3≤n):
    Tendsto (fun γ:ℝ=>variance (gpSample n γ) (U n)/γ^2) atTop
      (𝓝 (3*(3*(n:ℝ)^2-6*(n:ℝ)+1)/(5*(n:ℝ)*((n:ℝ)-1)*((n:ℝ)-2)))):=by
  letI := E.sample_prob n
  have hL:∀ γ:ℝ,L2 (expSample n) (fun x=>U n (couple γ x)/γ):=by
    intro γ
    simpa [Function.comp_def,div_eq_mul_inv,mul_comm] using
      (U_coupled_L2 E n γ).smul (γ⁻¹)
  have hh:=C (expSample n) (fun γ x=>U n (couple γ x)/γ) (ULim n)
    (ULim_exact E hn).1 (Filter.Eventually.of_forall hL) (U_mse_limit E hn)
  rw [(ULim_exact E hn).2] at hh
  exact hh.congr' (Filter.Eventually.of_forall (U_scaled_variance E n))

/-- Exact all-fixed-n shape asymptotic, not a large-sample limit:
the variance gap divided by γ² converges to the explicit positive
rational function in the pinned theorem. -/
theorem variance_gap_limit (E:KnownExp) (C:KnownVarianceContinuity) {n:ℕ} (hn:3≤n):
    Tendsto (fun γ:ℝ=>(variance (gpSample n γ) (U n)-variance (gpSample n γ) (V n))/γ^2)
      atTop (𝓝 (gapConst n)):=by
  have ht:=(U_variance_limit E C hn).sub (V_variance_limit E C hn)
  have he:=gap_formula hn
  rw [triple_variance_formula hn,pair_variance_formula hn] at he
  rw [he] at ht
  exact ht.congr' (Filter.Eventually.of_forall (fun γ=>by ring))

/-- Uniformly minimum variance unbiased in the exact all-real shape
standard GP iid model, against every measurable globally unbiased
finite-variance estimator. -/
def UMVUE (n:ℕ) (f:Sample n→ℝ):Prop :=
  Unbiased n f ∧ ∀ v:Sample n→ℝ,Unbiased n v→
    ∀ γ:ℝ,variance (gpSample n γ) f≤variance (gpSample n γ) v

theorem eventual_V_better (E:KnownExp) (C:KnownVarianceContinuity) {n:ℕ} (hn:3≤n):
    ∀ᶠ γ:ℝ in atTop,variance (gpSample n γ) (V n)<variance (gpSample n γ) (U n):=by
  have ht:=variance_gap_limit E C hn
  have he:=ht.eventually (lt_mem_nhds (gap_pos hn))
  filter_upwards [he,eventually_gt_atTop (0:ℝ)] with γ hγ h0
  have hpos:0<(variance (gpSample n γ) (U n)-variance (gpSample n γ) (V n))/γ^2:=hγ
  have hh:0<variance (gpSample n γ) (U n)-variance (gpSample n γ) (V n):=
    by simpa using (lt_div_iff₀ (pow_pos h0 2)).mp hpos
  linarith

theorem not_umvue (E:KnownExp) (C:KnownVarianceContinuity) {n:ℕ} (hn:3≤n):
    ¬UMVUE n (U n):=by
  intro h
  obtain ⟨γ,hγ⟩:=(eventual_V_better E C hn).exists
  exact hγ.not_ge (h.2 (V n) (V_unbiased E hn) γ)

#print axioms variance_gap_limit
#print axioms eventual_V_better
#print axioms not_umvue
end Pickands
