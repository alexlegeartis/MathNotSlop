import Crossing
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace ST
open Set Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section

/-- Gamma integrability with arbitrary positive scale. -/
theorem gamma_scaled_integrable {μ c : ℝ} (hμ : 0<μ) (hc : 0<c) :
    IntegrableOn (fun s : ℝ => s^μ*Real.exp (-(c*s))) U := by
  let f := fun t : ℝ => Real.exp (-t)*t^μ
  have hf : IntegrableOn f U := by simpa [f,U] using Real.GammaIntegral_convergent (s:=1+μ) (by linarith)
  have hg := (integrableOn_Ioi_comp_mul_left_iff f 0 hc).2 (by simpa [U] using hf)
  apply IntegrableOn.congr_fun (hg.const_mul (c^(-μ))) _ measurableSet_Ioi
  intro s hs
  have hs' : 0<s := hs
  dsimp [f]
  rw [Real.mul_rpow hc.le hs'.le,Real.rpow_neg hc.le]
  field_simp [(Real.rpow_pos_of_pos hc μ).ne']

def dterm (μ x : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  (2*F x*N n) * (s^μ * Real.exp (-((N n)^2+x)*F x*s))

theorem dterm_integrable {μ x : ℝ} (hμ : 0<μ) (hx : 0≤x) (n : ℕ) :
    IntegrableOn (dterm μ x n) U := by
  have hc : 0<((N n)^2+x)*F x := mul_pos
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos (N_pos n)) hx) (F_pos hx)
  apply IntegrableOn.congr_fun ((gamma_scaled_integrable hμ hc).const_mul (2*F x*N n)) _ measurableSet_Ioi
  intro s hs
  unfold dterm
  congr 2
  ring

theorem dterm_nonneg {μ x : ℝ} (hμ : 0<μ) (hx : 0≤x) (n : ℕ) {s : ℝ} (hs : s∈U) :
    0≤dterm μ x n s := by
  unfold dterm
  exact mul_nonneg (by positivity [F_pos hx,N_pos n])
    (mul_nonneg (Real.rpow_nonneg (show 0≤s from hs.le) _) (Real.exp_pos _).le)

/-- Exact termwise gamma calculation after normalizing the density. -/
theorem dterm_integral {μ x : ℝ} (hμ : 0<μ) (hx : 0≤x) (n : ℕ) :
    (∫ s in U, dterm μ x n s) =
      (Real.Gamma (1+μ)/(F x)^μ)*term (1+μ) x n := by
  let c := (N n)^2+x
  have hc : 0<c := add_pos_of_pos_of_nonneg (sq_pos_of_pos (N_pos n)) hx
  have hF := F_pos hx
  have he : dterm μ x n = fun s => (2*F x*N n)*(s^((1+μ)-1)*Real.exp (-((c*F x)*s))) := by
    funext s
    unfold dterm c
    rw [show 1+μ-1=μ by ring]
    congr 2
    ring
  rw [he,integral_const_mul]
  change (2*F x*N n)*(∫ s in Ioi 0, s^((1+μ)-1)*Real.exp (-((c*F x)*s))) = _
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith) (mul_pos hc hF)]
  unfold term
  change _ = (Real.Gamma (1+μ)/(F x)^μ)*(2*N n*c^(-(1+μ)))
  rw [one_div,← Real.rpow_neg_eq_inv_rpow,Real.mul_rpow hc.le hF.le,
    show -(1+μ)= -1 + -μ by ring,Real.rpow_add hc,Real.rpow_add hF,
    Real.rpow_neg_one,Real.rpow_neg_one,Real.rpow_neg hc.le,Real.rpow_neg hF.le]
  -- Cancel the normalizing scale; keep the c factor in its desired form.
  field_simp [hc.ne',hF.ne',(Real.rpow_pos_of_pos hc μ).ne',(Real.rpow_pos_of_pos hF μ).ne']

/-- The actual weighted density is the sum of the nonnegative gamma terms. -/
theorem dens_moment_tsum {μ x : ℝ} (hμ : 0<μ) (hx : 0≤x) {s : ℝ} (hs : 0<s) :
    s^(μ-1)*dens x s=∑' n, dterm μ x n s := by
  have hf := F_pos hx
  unfold dens A
  have he : (fun n => dterm μ x n s) = fun n => (s^(μ-1)*(2*(F x*s))*Real.exp (-x*F x*s))*kterm (F x*s) n := by
    funext n
    unfold dterm kterm
    rw [show -((N n)^2+x)*F x*s=(-x*F x*s)+ (-(N n)^2*(F x*s)) by ring,Real.exp_add]
    have hr : s^(μ-1)*s=s^μ := by
      calc
        s^(μ-1)*s = s^(μ-1)*s^(1:ℝ) := by rw [Real.rpow_one]
        _ = s^((μ-1)+1) := (Real.rpow_add hs _ _).symm
        _ = s^μ := by congr 1; ring
    rw [← hr]
    ring
  rw [he,tsum_mul_left]
  ring

theorem dnorm_integral {μ x : ℝ} (hμ : 0<μ) (hx : 0≤x) (n : ℕ) :
    (∫ s in U, ‖dterm μ x n s‖) = (∫ s in U, dterm μ x n s) := by
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  exact Real.norm_of_nonneg (dterm_nonneg hμ hx n hs)

/-- Tonelli/Bochner interchange justified by the exact summable scalar
integrals of the positive gamma terms. -/
theorem dens_moment_integral {μ x : ℝ} (hμ : 0<μ) (hx : 0≤x) :
    (∫ s in U, s^(μ-1)*dens x s) = (Real.Gamma (1+μ)/(F x)^μ)*M (1+μ) x := by
  have hs : Summable (fun n => ∫ s in U, ‖dterm μ x n s‖) := by
    simp_rw [dnorm_integral hμ hx,dterm_integral hμ hx]
    exact (term_summable (by linarith : 1<1+μ) hx).mul_left _
  have hsum := integral_tsum_of_summable_integral_norm
    (fun n=>dterm_integrable hμ hx n) hs
  calc
    (∫ s in U, s^(μ-1)*dens x s) = ∫ s in U, ∑' n, dterm μ x n s :=
      setIntegral_congr_fun measurableSet_Ioi (fun s hs=>dens_moment_tsum hμ hx hs)
    _ = ∑' n, ∫ s in U, dterm μ x n s := hsum.symm
    _ = _ := by simp_rw [dterm_integral hμ hx]; rw [tsum_mul_left]; rfl

theorem dens_moment_integrable {μ x : ℝ} (hμ : 0<μ) (hx : 0≤x) :
    IntegrableOn (fun s=>s^(μ-1)*dens x s) U := by
  by_contra hn
  have he := dens_moment_integral hμ hx
  rw [integral_undef hn] at he
  have hp : 0 < (Real.Gamma (1+μ)/(F x)^μ)*M (1+μ) x := mul_pos (div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.rpow_pos_of_pos (F_pos hx) μ))
    (M_pos (ν:=1+μ) (by linarith) hx)
  linarith

theorem dens_integral {x : ℝ} (hx : 0≤x) : (∫ s in U, dens x s)=1 := by
  have h := dens_moment_integral (μ:=1) (by norm_num) hx
  norm_num [Real.Gamma_two] at h
  change _ = (F x)⁻¹ * F x at h
  simpa [(F_pos hx).ne'] using h

theorem dens_integrable {x : ℝ} (hx : 0≤x) : IntegrableOn (dens x) U := by
  simpa using dens_moment_integrable (μ:=1) (by norm_num) hx

theorem ratio_moment {μ x : ℝ} (hμ : 0<μ) (hx : 0≤x) :
    ratio μ x = (Real.Gamma (1+μ)/2)*(∫ s in U, s^(μ-1)*dens x s) := by
  rw [dens_moment_integral hμ hx]
  unfold ratio
  ring

end
end ST
