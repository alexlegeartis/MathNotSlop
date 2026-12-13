import BarrierConcreteAsymptotic
import BarrierPublishedCounts
open Filter Topology
namespace OSP.Erdos413

theorem boundary_count_negligible {ε : ℝ} (hε : 0<ε) (B : ℝ) :
    ∀ᶠ x : ℕ in atTop, ((numberLabels ε (scaleL x)+2:ℕ):ℝ)/(x:ℝ) ≤
      Real.exp (-B*(scaleL x)^2) := by
  let C := 1000*(1+ε)
  have hc : 0<C := by dsimp [C];positivity
  filter_upwards [crt_integer_transfer_error C hc,scaleL_atTop.eventually_ge_atTop 1,
    power_error_below_loglog (show (0:ℝ)<7/10 by norm_num) B,
    ((upperIndex_atTop hc).comp scaleL_atTop).eventually_gt_atTop 0,
    eventually_gt_atTop (1:ℕ)] with x he hL hE hy hx
  let m := numberLabels ε (scaleL x)+2
  have Hm : 0<m := by dsimp [m];omega
  have ha : (m:ℝ)≤C*scaleL x := by
    have H : (numberLabels ε (scaleL x):ℝ)≤ε*scaleL x :=
      Nat.floor_le (by positivity)
    dsimp [m,C]
    push_cast only [Nat.cast_add,Nat.cast_ofNat]
    nlinarith only [H,hL,hε,mul_nonneg hε.le (sub_nonneg.mpr hL)]
  have hb : (1:ℝ)≤(C/5)*(scaleL x)^2 := by
    dsimp [C]
    have H : (1:ℝ)≤(scaleL x)^2 := by nlinarith
    nlinarith only [H,mul_nonneg hε.le (sq_nonneg (scaleL x))]
  have H := he m 0 1 Hm ha (by simpa only [add_zero,Nat.cast_one] using hb)
  norm_num only [zero_add,Nat.cast_one,add_zero,one_mul,pow_one] at H
  have HY : (1:ℝ)≤upperIndex C (scaleL x) := by exact_mod_cast hy
  have HM : (m:ℝ)≤(m:ℝ)*(upperIndex C (scaleL x):ℝ) :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) HY
  exact ((div_le_div_of_nonneg_right HM (Nat.cast_nonneg _)).trans H).trans hE

theorem rate_published_relaxation {ε : ℝ} (hε : 0<ε) (hmert : PrimeHarmonicMertens) :
    let C := 1000*(1+ε)
    Tendsto (fun x : ℕ => Real.log ((relaxedPublishedCount ε C x:ℝ)/x)/(scaleL x)^2)
      atTop (𝓝 (-(ε/4))) := by
  dsimp only
  let C := 1000*(1+ε)
  let A (x : ℕ) := (relaxedPublishedCount ε C x:ℝ)/x
  let Q (x : ℕ) := (scaleL x)^2
  change Tendsto (fun x : ℕ => Real.log (A x)/Q x) atTop (𝓝 (-(ε/4)))
  apply log_rate_squeeze A Q ε
  intro δ hδ
  filter_upwards [reduced_window_exp_bounds hε hmert (δ/2) (by positivity),
    boundary_count_negligible hε (ε/4+δ+1),
    window_numberLabels_eventually ε hε, eventually_gt_atTop (1:ℕ),
    scale_sq_goes_atTop.eventually_ge_atTop (2*Real.log 2/δ),
    scale_sq_goes_atTop.eventually_ge_atTop (Real.log 4)]
    with x hB hE hm hx h2 h4
  rcases hB with ⟨hq,hlo,hhi⟩
  have hx0 : (0:ℝ)<x := Nat.cast_pos.mpr (by omega)
  let a := (relaxedCount ε C x:ℝ)/x
  let e := ((numberLabels ε (scaleL x)+2:ℕ):ℝ)/(x:ℝ)
  have hcmp := published_count_comparison ε C x hm
  have hb1 : a-e≤A x := by
    have H : (relaxedCount ε C x:ℝ)≤
        (relaxedPublishedCount ε C x:ℝ)+((numberLabels ε (scaleL x)+2:ℕ):ℝ) := by
      exact_mod_cast hcmp.1.trans (Nat.add_le_add_left (by omega) _)
    change (relaxedCount ε C x:ℝ)/x- e≤(relaxedPublishedCount ε C x:ℝ)/x
    apply sub_le_iff_le_add.mpr
    rw [show (relaxedPublishedCount ε C x:ℝ)/x+e =
      ((relaxedPublishedCount ε C x:ℝ)+((numberLabels ε (scaleL x)+2:ℕ):ℝ))/x by exact (add_div _ _ _).symm]
    exact div_le_div_of_nonneg_right H hx0.le
  have hb2 : A x≤a+e := by
    have H : (relaxedPublishedCount ε C x:ℝ)≤
        (relaxedCount ε C x:ℝ)+((numberLabels ε (scaleL x)+2:ℕ):ℝ) := by
      exact_mod_cast hcmp.2.trans (Nat.add_le_add_left (by omega) _)
    change (relaxedPublishedCount ε C x:ℝ)/x≤
      (relaxedCount ε C x:ℝ)/x+((numberLabels ε (scaleL x)+2:ℕ):ℝ)/x
    rw [← add_div]
    exact div_le_div_of_nonneg_right H hx0.le
  change 0<Q x at hq
  have h2' : Real.log 2≤(δ/2)*Q x := by
    have H := (div_le_iff₀ hδ).mp h2
    change 2*Real.log 2≤Q x*δ at H
    linarith only [H]
  have hE' : e≤Real.exp (-(ε/4+δ)*Q x)/4 := by
    apply hE.trans
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr
    conv_lhs => rw [mul_comm, ← Real.exp_log (by norm_num : (0:ℝ)<4), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    change Real.log 4≤Q x at h4
    simp only [Real.exp_log (by norm_num : (0:ℝ)<4)]
    change Real.log 4 + -(ε/4+δ+1)*Q x ≤ -(ε/4+δ)*Q x
    linarith only [h4]
  have ha : Real.exp (-(ε/4+δ)*Q x)≤a := by
    convert hlo using 2 <;> ring
  refine ⟨hq,lower_rate_composition (Q x) ε δ (A x) a e 0 (by rw [sub_zero]; exact hb1)
    ha hE' (by positivity) (h2'.trans (by nlinarith only [mul_nonneg hδ.le hq.le])),?_⟩
  have hs : Real.exp (-(ε/4-3*(δ/2))*Q x) ≤
      (1/2:ℝ)*Real.exp (-(ε/4-3*δ)*Q x) := by
    rw [show (1/2:ℝ)*Real.exp (-(ε/4-3*δ)*Q x) =
      Real.exp (-(ε/4-3*δ)*Q x)/2 by ring]
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    conv_lhs => rw [mul_comm,← Real.exp_log (by norm_num : (0:ℝ)<2),← Real.exp_add]
    exact Real.exp_le_exp.mpr (by simp only [Real.exp_log (by norm_num : (0:ℝ)<2)]; nlinarith only [h2',mul_nonneg hδ.le hq.le])
  have hs' : Real.exp (-(ε/4+δ)*Q x)/4≤
      (1/2:ℝ)*Real.exp (-(ε/4-3*δ)*Q x) := by
    have hh := Real.exp_le_exp.mpr (show -(ε/4+δ)*Q x≤-(ε/4-3*δ)*Q x by
      nlinarith only [mul_nonneg hδ.le hq.le])
    linarith only [hh,Real.exp_pos (-(ε/4-3*δ)*Q x)]
  change a ≤ Real.exp (-(ε/4-3*(δ/2))*Q x) at hhi
  exact hb2.trans (by linarith only [hhi,hs,hE',hs'])

theorem true_barrier_upper_rate {ε : ℝ} (hε : 0<ε) (hmert : PrimeHarmonicMertens)
    (f : ℕ → ℕ) (hf : ∀ n,omegaDistinct n≤f n) :
    ∀ δ > 0, ∀ᶠ x : ℕ in atTop, (trueBarrierCount ε f x:ℝ)/x ≤
      Real.exp (-(ε/4-δ)*(scaleL x)^2) := by
  let C := 1000*(1+ε)
  intro δ hδ
  have H := rate_published_relaxation hε hmert
  have Hpos : ∀ᶠ x : ℕ in atTop, 0<(scaleL x)^2 := scale_sq_goes_atTop.eventually_gt_atTop 0
  -- A positive normalized count follows from the actual lower estimate, even though log 0 is defined.
  have hA : ∀ᶠ x : ℕ in atTop, 0<(relaxedPublishedCount ε C x:ℝ)/x := by
    filter_upwards [reduced_window_exp_bounds hε hmert 1 (by norm_num),
      boundary_count_negligible hε (ε/4+3), window_numberLabels_eventually ε hε,
      scale_sq_goes_atTop.eventually_gt_atTop 0,eventually_gt_atTop (1:ℕ)] with x hr he hm hq hx
    have Hc := (published_count_comparison ε C x hm).1
    have Hx : (0:ℝ)<x := Nat.cast_pos.mpr (by omega)
    have Hc' : (relaxedCount ε C x:ℝ) ≤ (relaxedPublishedCount ε C x:ℝ) +
      ((numberLabels ε (scaleL x)+2:ℕ):ℝ) := by
      exact_mod_cast Hc.trans (Nat.add_le_add_left (by omega) _)
    have HD := div_le_div_of_nonneg_right Hc' Hx.le
    rw [add_div] at HD
    have he' : Real.exp (-(ε/4+3)*(scaleL x)^2) <
      Real.exp (-(ε/4+2*1)*(scaleL x)^2) := Real.exp_lt_exp.mpr (by linarith)
    linarith only [hr.2.1,he,he',HD]
  have HT := exp_loss_eventually hA Hpos H (δ/2) (by positivity)
  filter_upwards [HT,boundary_count_negligible hε (ε/4+δ+1),
    scale_sq_goes_atTop.eventually_ge_atTop (2*Real.log 2/δ),eventually_gt_atTop (1:ℕ),
    Hpos] with x hb he h2 hx hq
  have Hx : (0:ℝ)<x := Nat.cast_pos.mpr (by omega)
  have hc := true_count_comparison hε C x f hf
  have hc' : (trueBarrierCount ε f x:ℝ)≤(relaxedPublishedCount ε C x:ℝ)+
      ((numberLabels ε (scaleL x)+2:ℕ):ℝ) := by
    exact_mod_cast hc.trans (Nat.add_le_add_left (by omega) _)
  have J := div_le_div_of_nonneg_right hc' Hx.le
  rw [add_div] at J
  have hl : Real.log 2≤δ/2*(scaleL x)^2 := by
    have H := (div_le_iff₀ hδ).mp h2
    linarith only [H]
  have hsmall : Real.exp (-(ε/4+δ+1)*(scaleL x)^2)≤
      Real.exp ((-(ε/4)+δ/2)*(scaleL x)^2) := Real.exp_le_exp.mpr (by
        nlinarith only [hq,mul_nonneg hδ.le hq.le])
  have hhalf : Real.exp ((-(ε/4)+δ/2)*(scaleL x)^2)≤
      Real.exp (-(ε/4-δ)*(scaleL x)^2)/2 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    conv_lhs => rw [mul_comm,← Real.exp_log (by norm_num : (0:ℝ)<2),← Real.exp_add]
    exact Real.exp_le_exp.mpr (by simp only [Real.exp_log (by norm_num : (0:ℝ)<2)]; linarith only [hl])
  linarith only [J,hb.2,he,hsmall,hhalf]

theorem omega_and_Omega_barrier_upper_rate {ε : ℝ} (hε : 0<ε) (hmert : PrimeHarmonicMertens) :
    ∀ δ > 0, ∀ᶠ x : ℕ in atTop,
      (trueBarrierCount ε omegaDistinct x:ℝ)/x ≤ Real.exp (-(ε/4-δ)*(scaleL x)^2) ∧
      (trueBarrierCount ε omegaWithMultiplicity x:ℝ)/x ≤ Real.exp (-(ε/4-δ)*(scaleL x)^2) := by
  intro δ hδ
  exact (true_barrier_upper_rate hε hmert omegaDistinct (fun _ => le_rfl) δ hδ).and
    (true_barrier_upper_rate hε hmert omegaWithMultiplicity distinct_le_multiplicity δ hδ)

#print axioms rate_published_relaxation
#print axioms omega_and_Omega_barrier_upper_rate
end OSP.Erdos413
