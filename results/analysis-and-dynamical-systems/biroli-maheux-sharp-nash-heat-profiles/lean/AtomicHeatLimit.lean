import AtomicHeat
open Real Filter Set
open scoped Topology
noncomputable section
namespace BM
theorem diag_lower_exp (a ε : ℝ) (ha : 0<a) (he : 0<ε) (he' : ε<1) :
    ∃ c>0, ∀ᶠ r : ℝ in atTop,
      c*Real.exp ((1-ε)*r)≤diagLogHeat a (diagTime a r) := by
  let k := (1-ε/2)^a
  have hk : 0<k := Real.rpow_pos_of_pos (by linarith) _
  have hk1 : k<1 := Real.rpow_lt_one (by linarith) (by linarith) ha
  let c := (1-k)/4
  have hc : 0<c := by dsimp [c]; linarith
  refine ⟨c,hc,?_⟩
  have hA := Real.tendsto_exp_atTop.comp ((tendsto_id (α := ℝ)).const_mul_atTop (show 0<1-ε by linarith))
  have hB := Real.tendsto_exp_atTop.comp ((tendsto_id (α := ℝ)).const_mul_atTop (show 0<ε/2 by linarith))
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_atTop.1 hA) (max (1+Real.exp 1) (-(Real.log Z/2)/c)),
    (tendsto_atTop.1 hB) 2] with r hr hA' hB'
  change max (1+Real.exp 1) (-(Real.log Z/2)/c)≤Real.exp ((1-ε)*r) at hA'
  change 2≤Real.exp ((ε/2)*r) at hB'
  let n := ⌊Real.exp ((1-ε)*r)⌋₊
  have hnlo : Real.exp ((1-ε)*r)≤ index n := by unfold index n; linarith [Nat.lt_floor_add_one (Real.exp ((1-ε)*r))]
  have hnhi : index n≤Real.exp ((1-ε)*r)+1 := by unfold index n; linarith [Nat.floor_le (Real.exp_nonneg ((1-ε)*r))]
  have hex : index n+Real.exp 1≤Real.exp ((1-ε/2)*r) := by
    rw [show (1-ε/2)*r=(1-ε)*r+(ε/2)*r by ring,Real.exp_add]
    have h := mul_le_mul_of_nonneg_left hB' (Real.exp_nonneg ((1-ε)*r))
    have h2 := (le_max_left (1+Real.exp 1) (-(Real.log Z/2)/c)).trans hA'
    linarith
  have hlog : Real.log (index n+Real.exp 1)≤(1-ε/2)*r := (Real.log_le_iff_le_exp (by linarith [index_pos n,Real.exp_pos 1])).2 hex
  have hrate : rate a n≤k*r^a := by
    rw [←Real.mul_rpow (show 0≤1-ε/2 by linarith) hr.le]
    exact Real.rpow_le_rpow (le_of_lt (log_index_pos n)) hlog ha.le
  have hrp : 0<r^a := Real.rpow_pos_of_pos hr _
  have hterm : diagTime a r*lam a n≤ index n*k/2 := by
    unfold diagTime lam
    have hh := mul_le_mul_of_nonneg_left hrate (le_of_lt (index_pos n))
    apply (mul_le_mul_iff_right₀ (show 0<2*r^a by positivity)).1
    field_simp [hrp.ne']
    nlinarith only [hh]
  have hmul := mul_le_mul_of_nonneg_left hnlo (show 0≤(1-k)/2 by linarith)
  have hcdom : -(Real.log Z/2)≤c*Real.exp ((1-ε)*r) := by
    have hC := (le_max_right (1+Real.exp 1) (-(Real.log Z/2)/c)).trans hA'
    have hh := (div_le_iff₀ hc).1 hC
    nlinarith only [hh]
  have h := diagExp_le a r ha hr n
  unfold diagExp at h
  dsimp [c] at *
  nlinarith only [hterm,hmul,hcdom,h]

theorem diag_upper_exp (a : ℝ) (ha : 0<a) :
    ∀ᶠ r : ℝ in atTop, diagLogHeat a (diagTime a r)≤Real.exp r := by
  filter_upwards [eventually_gt_atTop (0:ℝ),(tendsto_atTop.1 Real.tendsto_exp_atTop) (Real.log Z)] with r hr h
  linarith [diagLog_upper a r ha hr]

theorem diag_loglog_limit (a : ℝ) (ha : 0<a) :
    Tendsto (fun r : ℝ => Real.log (Real.log (diagHeat a (diagTime a r)))/r) atTop (𝓝 1) := by
  rw [tendsto_order]
  constructor
  · intro l hl
    let ε := min (1/2) ((1-l)/2)
    have he : 0<ε := lt_min (by norm_num) (by linarith)
    have he' : ε<1 := (min_le_left _ _).trans_lt (by norm_num)
    have htarget : l<1-ε := by
      have hh : ε≤(1-l)/2 := min_le_right _ _
      linarith
    obtain ⟨c,hc,hlo⟩ := diag_lower_exp a ε ha he he'
    have hd : Tendsto (fun r : ℝ => Real.log c/r) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_zero : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0)).const_mul (Real.log c)
      simpa [div_eq_mul_inv] using this
    have ht := (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1-ε)) atTop (𝓝 (1-ε))).add hd
    simp only [add_zero] at ht
    filter_upwards [hlo,eventually_gt_atTop (0:ℝ),(tendsto_order.mp ht).1 l htarget] with r h hr hlt
    rw [diag_heat_exact a r ha hr, Real.log_exp]
    have H := Real.log_le_log (mul_pos hc (Real.exp_pos _)) h
    rw [Real.log_mul hc.ne' (Real.exp_ne_zero _), Real.log_exp] at H
    have hdiv := (div_le_div_iff_of_pos_right hr).2 H
    have heq : (Real.log c+(1-ε)*r)/r=1-ε+Real.log c/r := by field_simp [hr.ne']; ring
    rw [heq] at hdiv
    exact hlt.trans_le hdiv
  · intro u hu
    obtain ⟨c,hc,hlo⟩ := diag_lower_exp a (1/2) ha (by norm_num) (by norm_num)
    filter_upwards [diag_upper_exp a ha,hlo,eventually_gt_atTop (0:ℝ)] with r h hlo hr
    rw [diag_heat_exact a r ha hr,Real.log_exp]
    have hpos : 0<diagLogHeat a (diagTime a r) := (mul_pos hc (Real.exp_pos _)).trans_le hlo
    have hh := Real.log_le_log hpos h
    rw [Real.log_exp] at hh
    apply lt_of_le_of_lt ((div_le_iff₀ hr).2 (by simpa using hh)) hu
end BM

