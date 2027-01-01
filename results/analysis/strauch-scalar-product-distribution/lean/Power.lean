import Recurrence
import Mathlib.Analysis.Calculus.ParametricIntegral

open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Strauch
noncomputable section

def phi (g : ℝ → ℝ) (p t : ℝ) :=
  if 0 < t then (1-Real.exp (-p*t))*(g t/t) else 0
def F (g : ℝ → ℝ) (p : ℝ) := ∫ t : ℝ, phi g p t

theorem phi_meas (g : ℝ → ℝ) (hg : Measurable g) (p : ℝ) : Measurable (phi g p) := by
  unfold phi
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  exact (measurable_const.sub (Real.measurable_exp.comp (measurable_const.mul measurable_id))).mul
    (hg.div measurable_id)

theorem phi_bound (g : ℝ → ℝ) (p t : ℝ) (hp : 0 ≤ p) :
    ‖phi g p t‖ ≤ p * ‖g t‖ := by
  by_cases ht : 0 < t
  · rw [phi,if_pos ht,norm_mul,Real.norm_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))),
      norm_div,Real.norm_of_nonneg ht.le]
    have h := Real.add_one_le_exp (-p*t)
    have h' : (1-Real.exp (-p*t)) ≤ p*t := by linarith
    have hh := mul_le_mul_of_nonneg_right h' (div_nonneg (norm_nonneg (g t)) ht.le)
    calc
      _ ≤ p*t * (‖g t‖/t) := hh
      _ = p*‖g t‖ := by field_simp
  · rw [phi,if_neg ht,norm_zero]; positivity

theorem phi_integrable (g : ℝ → ℝ) (p : ℝ) (hp : 0 ≤ p)
    (hg : Measurable g) (hi : Integrable g volume) :
    Integrable (phi g p) volume :=
  (hi.norm.const_mul p).mono' (phi_meas g hg p).aestronglyMeasurable
    (Eventually.of_forall fun t => phi_bound g p t hp)

theorem phi_deriv (g : ℝ → ℝ) (h0 : ∀ t ≤ 0, g t = 0) (p t : ℝ) :
    HasDerivAt (fun u => phi g u t) (weight p t * g t) p := by
  by_cases ht : 0 < t
  · have h1 := (hasDerivAt_id p).const_mul (-1:ℝ)
    have h2 := (h1.mul_const t).exp
    have hd := ((hasDerivAt_const p (1:ℝ)).sub h2).mul_const (g t/t)
    have hfun : (fun u => phi g u t) = (fun u => (1-Real.exp (-1 * id u * t))*(g t/t)) := by
      funext u; simp [phi,ht]
    have hval : weight p t * g t =
      (0-Real.exp (-1 * id p * t)*(-1*1*t))*(g t/t) := by
      simp [weight,max_eq_left ht.le]
      field_simp
    rw [hfun,hval]
    exact hd
  · simp only [phi,if_neg ht,h0 t (not_lt.mp ht),mul_zero]
    exact hasDerivAt_const p 0

theorem F_deriv (g : ℝ → ℝ) (hg : Measurable g) (hi : Integrable g volume)
    (h0 : ∀ t ≤ 0, g t = 0) (p : ℝ) (hp : 0 < p) :
    HasDerivAt (F g) (LT g p) p := by
  have hh : ∀ᶠ u in 𝓝 p, AEStronglyMeasurable (phi g u) volume :=
    Eventually.of_forall fun u => (phi_meas g hg u).aestronglyMeasurable
  have hm : AEStronglyMeasurable (fun t => weight p t * g t) volume :=
    ((show Continuous (weight p) by unfold weight; fun_prop).measurable.mul hg).aestronglyMeasurable
  have hb : ∀ᵐ t : ℝ ∂volume, ∀ u ∈ Ioi 0, ‖weight u t * g t‖ ≤ ‖g t‖ := by
    filter_upwards with t u hu
    rw [norm_mul,show ‖weight u t‖ = weight u t from Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (weight_le u t hu.le)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioi_mem_nhds hp)
    hh (phi_integrable g p hp.le hg hi) hm hb hi.norm
    (Eventually.of_forall fun t u _ => phi_deriv g h0 u t)).2

theorem F_zero (g : ℝ → ℝ) : F g 0 = 0 := by
  unfold F phi
  simp

theorem F_bound (g : ℝ → ℝ) (p : ℝ) (hp : 0 ≤ p)
    (hg : Measurable g) (hi : Integrable g volume) :
    ‖F g p‖ ≤ p * ∫ t, ‖g t‖ := by
  unfold F
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul]
  exact integral_mono_ae (phi_integrable g p hp hg hi).norm (hi.norm.const_mul p)
    (Eventually.of_forall fun t => phi_bound g p t hp)

theorem F_cont_zero (g : ℝ → ℝ) (hg : Measurable g) (hi : Integrable g volume) :
    ContinuousWithinAt (F g) (Ici 0) 0 := by
  rw [ContinuousWithinAt,F_zero]
  have hb : ∀ᶠ x in 𝓝[Ici (0:ℝ)] 0, ‖F g x‖ ≤ x * ∫ t, ‖g t‖ := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact F_bound g x hx hg hi
  have ht : Tendsto (fun p : ℝ => p * ∫ t, ‖g t‖) (𝓝[Ici 0] 0) (𝓝 0) := by
    have hh : Tendsto (fun p : ℝ => p * ∫ t, ‖g t‖) (𝓝[Ici 0] 0)
          (𝓝 ((0:ℝ) * ∫ t, ‖g t‖)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds
    simpa using hh
  exact squeeze_zero_norm' hb ht


theorem F_cont_nonneg (g : ℝ → ℝ) (hg : Measurable g) (hi : Integrable g volume)
    (h0 : ∀ t ≤ 0, g t = 0) : ContinuousOn (F g) (Ici 0) := by
  intro x hx
  rcases eq_or_lt_of_le (show 0 ≤ x from hx) with h|h
  · rw [← h]; exact F_cont_zero g hg hi
  · exact (F_deriv g hg hi h0 x h).continuousAt.continuousWithinAt

def P (n : ℕ) (p : ℝ) := (n+1 : ℕ) * F (diff (H n)) p

theorem P_zero (n : ℕ) : P n 0 = 0 := by simp [P,F_zero]
theorem P_cont (n : ℕ) : ContinuousOn (P n) (Ici 0) :=
  continuousOn_const.mul (F_cont_nonneg _ (diff_meas _ (H_meas n)) (diffH_integrable n)
    (diff_zero_nonpos n))

theorem P_deriv (n : ℕ) (p : ℝ) (hp : 0 < p) :
    HasDerivAt (P n) ((n+1 : ℕ) * LT (diff (H n)) p) p :=
  (F_deriv _ (diff_meas _ (H_meas n)) (diffH_integrable n) (diff_zero_nonpos n) p hp).const_mul _

theorem P_eq (n : ℕ) (p : ℝ) (hp : 0 < p) : P n p = p * LT (H (n+1)) p := by
  have h : LT (H (n+1)) p = ((n+1 : ℕ) : ℝ) * LT (R (diff (H n))) p := by
    unfold LT
    simp_rw [H_succ,mul_left_comm (weight p _),integral_const_mul]
  change ((n+1 : ℕ) : ℝ) * F (diff (H n)) p = p * LT (H (n+1)) p
  rw [h]
  have he := LT_R (diff (H n)) p hp (diff_meas _ (H_meas n)) (diffH_integrable n)
  change p * LT (R (diff (H n))) p = F (diff (H n)) p at he
  rw [← he]
  ring

theorem P0_deriv (p : ℝ) (hp : 0 < p) :
    HasDerivAt (P 0) ((1-Real.exp (-p))/p) p := by
  simpa [LT_diff0 p hp] using P_deriv 0 p hp

theorem P_power (n : ℕ) (p : ℝ) (hp : 0 ≤ p) : P n p = (P 0 p)^(n+1) := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    by_cases hz : p = 0
    · simp [hz,P_zero]
    have hp' : 0 < p := lt_of_le_of_ne hp (Ne.symm hz)
    let G := fun u => P (n+1) u - (P 0 u)^(n+2)
    have hcont : ContinuousOn G (Icc 0 p) :=
      ((P_cont (n+1)).sub ((P_cont 0).pow (n+2))).mono Icc_subset_Ici_self
    have hder : ∀ u ∈ Ioo 0 p, HasDerivAt G 0 u := by
      intro u hu
      have h := P_deriv (n+1) u hu.1
      rw [LT_diff (H (n+1)) (H_zero_nonpos (n+1)) (H_integrable n) u hu.1.le] at h
      have hprod : u * LT (H (n+1)) u = (P 0 u)^(n+1) := by rw [← P_eq n u hu.1, ih u hu.1.le]
      have hLT : LT (H (n+1)) u = (P 0 u)^(n+1)/u := by
        apply (eq_div_iff hu.1.ne').2
        simpa [mul_comm] using hprod
      rw [hLT] at h
      have hpow := (P0_deriv u hu.1).pow (n+2)
      have hval : ((↑(n+1+1) : ℝ) * ((1-Real.exp (-u))*(P 0 u^(n+1)/u))) -
          ((↑(n+2) : ℝ) * P 0 u^(n+2-1)*((1-Real.exp (-u))/u)) = 0 := by
        rw [show n+2-1=n+1 by omega]
        push_cast
        ring
      have hd := h.sub hpow
      change HasDerivAt G (((↑(n+1+1) : ℝ) * ((1-Real.exp (-u))*(P 0 u^(n+1)/u))) -
          ((↑(n+2) : ℝ) * P 0 u^(n+2-1)*((1-Real.exp (-u))/u))) u at hd
      rwa [hval] at hd
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hp hcont hder
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0:ℝ)) volume 0 p)
    simp [G,P_zero] at hh
    linarith

theorem transform_power (n : ℕ) (p : ℝ) (hp : 0 < p) :
    p * LT (H (n+1)) p = (p * LT (H 1) p)^(n+1) := by
  rw [← P_eq n p hp, ← P_eq 0 p hp, P_power n p hp.le]

end
end Strauch
