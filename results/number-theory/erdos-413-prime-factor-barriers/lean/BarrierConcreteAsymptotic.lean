import BarrierConcreteUpper
import BarrierAsymptotic
open Filter Topology
open scoped BigOperators
namespace OSP.Erdos413

theorem independent_weight_pos_eventually {ε C : ℝ} (hε : 0<ε) (hC : 0<C) (hm : PrimeHarmonicMertens) :
    ∀ᶠ x : ℕ in atTop, 0<lowerIndependentWeight ε C x := by
  filter_upwards [window_vacancy_positive (C:=C) hε,scaleL_atTop.eventually_gt_atTop 0,
    (tendsto_order.1 (window_shifted_rate hε hC hm)).1 (1/2) (by norm_num),
    (tendsto_order.1 (window_collision_rate hε hC hm)).2 1 (by norm_num)]
    with x hV hL hR hE
  have H := (lt_div_iff₀ hL).mp hR
  have h : 0<shiftedWindowMass ε C x :=
    (mul_pos (by norm_num : (0:ℝ)<1/2) hL).trans H
  unfold lowerIndependentWeight
  exact mul_pos (mul_pos hV (div_pos (pow_pos h _) (Finset.prod_pos fun i _ =>
    Nat.cast_pos.mpr (Nat.factorial_pos (labelCount ε i)))))
    (sub_pos.mpr hE)

theorem scale_sq_goes_atTop : Tendsto (fun x : ℕ => (scaleL x)^2) atTop atTop :=
  (tendsto_pow_atTop (by decide : (2:ℕ)≠0)).comp scaleL_atTop

theorem reduced_window_exp_bounds {ε : ℝ} (hε : 0<ε) (hm : PrimeHarmonicMertens) :
    let C := 1000*(1+ε)
    ∀ δ > 0, ∀ᶠ x : ℕ in atTop,
      0<(scaleL x)^2 ∧
      Real.exp (-(ε/4+2*δ)*(scaleL x)^2) ≤ (relaxedCount ε C x:ℝ)/x ∧
      (relaxedCount ε C x:ℝ)/x ≤ Real.exp (-(ε/4-3*δ)*(scaleL x)^2) := by
  dsimp only
  let C := 1000*(1+ε)
  have hc : 0<C := by dsimp [C];positivity
  let A (x : ℕ) := (relaxedCount ε C x:ℝ)/x
  let Q (x : ℕ) := (scaleL x)^2
  change ∀ δ > 0, ∀ᶠ x : ℕ in atTop, 0<Q x ∧
    Real.exp (-(ε/4+2*δ)*Q x) ≤ A x ∧ A x ≤ Real.exp (-(ε/4-3*δ)*Q x)
  intro δ hδ
  have hq : ∀ᶠ x : ℕ in atTop, 0<Q x :=
    scale_sq_goes_atTop.eventually_gt_atTop 0
  have hbound := power_error_below_loglog (show (0:ℝ)<7/10 by norm_num) (ε+δ+3)
  have hweights := exp_loss_eventually
    ((scaleL_atTop.eventually_gt_atTop 0).mono (fun x h => upper_weight_pos hε h))
    hq (upper_laplace_weight_rate hε) δ hδ
  have hmodel := exp_loss_eventually (independent_weight_pos_eventually hε hc hm)
    hq (lower_independent_weight_rate hε hc hm) (δ/2) (by positivity)
  have C2 := scale_sq_goes_atTop.eventually_ge_atTop (2*Real.log 2/δ)
  have C4 := scale_sq_goes_atTop.eventually_ge_atTop (Real.log 4)
  have C3 := scale_sq_goes_atTop.eventually_ge_atTop (Real.log 3/δ)
  filter_upwards [hq,hbound,hweights,hmodel,C2,C4,C3,concrete_lower_bound hε hm,
    concrete_upper_bound hε hm,(tendsto_order.1 (upper_laplace_rate hε hc hm)).1 (ε/2-δ) (by linarith),
    scaleL_atTop.eventually_gt_atTop 0]
    with x hqx herr hwt hM h2 h4 h3 hlo hup hmass hL
  change Real.exp (-(ε+δ+3)*Q x) ≥ Real.exp (-(7/10)*Real.log (x:ℝ)) at herr
  have hlog2 : Real.log 2≤(δ/2)*Q x := by
    have H := (div_le_iff₀ hδ).mp h2
    change 2*Real.log 2/δ≤Q x at h2
    nlinarith only [H]
  have hlog3 : Real.log 3≤δ*Q x := by
    have H := (div_le_iff₀ hδ).mp h3
    linarith only [H]
  have HD := Real.exp_le_exp.mpr (show -(ε+δ+3)*Q x ≤ -(ε/2-δ)*Q x by
    nlinarith only [mul_nonneg hε.le hqx.le,mul_nonneg hδ.le hqx.le,hqx])
  have ht := Real.exp_le_exp.mpr (show -(2+ε)*Q x ≤ -(ε/2-δ)*Q x by
    nlinarith only [mul_nonneg hε.le hqx.le,mul_nonneg hδ.le hqx.le,hqx])
  have hE := Real.exp_le_exp.mpr (show -upperMass ε C x ≤ -(ε/2-δ)*Q x by
    have H := (lt_div_iff₀ hqx).mp hmass
    change (ε/2-δ)*Q x < upperMass ε C x at H
    linarith only [H])
  have hwt' : Real.exp (-(ε/4+δ)*Q x) ≤ upperLaplaceWeight ε x := by
    convert hwt.1 using 2 <;> ring
  have hM' : Real.exp (-(ε/4+δ)*Q x) ≤ (1/2:ℝ)*lowerIndependentWeight ε C x := by
    rw [show (1/2:ℝ)*lowerIndependentWeight ε C x=lowerIndependentWeight ε C x/2 by ring]
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    conv_lhs => rw [mul_comm, ← Real.exp_log (by norm_num : (0:ℝ)<2), ← Real.exp_add]
    refine (Real.exp_le_exp.mpr ?_).trans hM.1
    change Real.log 2 + -(ε/4+δ)*Q x ≤ (-ε/4-δ/2)*Q x
    linarith only [hlog2]
  have he' : Real.exp (-(7/10)*Real.log (x:ℝ)) ≤ Real.exp (-(ε/4+δ)*Q x)/4 := by
    apply herr.trans
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr
    conv_lhs => rw [mul_comm (Real.exp _), ← Real.exp_log (by norm_num : (0:ℝ)<4), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    change Real.log 4 ≤ Q x at h4
    nlinarith only [h4,mul_nonneg hε.le hqx.le,hqx]
  refine ⟨hqx,?_,?_⟩
  · have hlo' : (1/2:ℝ)*lowerIndependentWeight ε C x -
        Real.exp (-(7/10)*Real.log (x:ℝ)) - 0 ≤ A x := by simpa [A,C] using hlo
    exact lower_rate_composition _ _ _ _ _ _ _ hlo' hM' he' (by positivity)
      (by linarith only [hlog2,mul_nonneg hδ.le hqx.le])
  · exact upper_rate_composition _ _ _ _ _ _ _ _ (upper_weight_pos hε hL) hup
      hE ht (herr.trans HD) hwt' hlog3

theorem reduced_window_density_rate {ε : ℝ} (hε : 0<ε) (hm : PrimeHarmonicMertens) :
    let C := 1000*(1+ε)
    Tendsto (fun x : ℕ => Real.log ((relaxedCount ε C x:ℝ)/x)/(scaleL x)^2)
      atTop (𝓝 (-(ε/4))) :=
  log_rate_squeeze _ _ ε (reduced_window_exp_bounds hε hm)

#print axioms reduced_window_density_rate
end OSP.Erdos413
