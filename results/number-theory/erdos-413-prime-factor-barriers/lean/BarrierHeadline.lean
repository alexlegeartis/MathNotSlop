import BarrierPublished
open Filter Topology
namespace OSP.Erdos413

theorem published_proportion_rate {ε : ℝ} (hε : 0<ε) (hmert : PrimeHarmonicMertens) :
    let C := 1000*(1+ε)
    Tendsto (fun x : ℕ => Real.log ((relaxedPublishedCount ε C x:ℝ)/
      ((x:ℝ)-(numberLabels ε (scaleL x):ℝ)))/(scaleL x)^2)
      atTop (𝓝 (-(ε/4))) := by
  dsimp only
  let C := 1000*(1+ε)
  let A (x : ℕ) := (relaxedPublishedCount ε C x:ℝ)/x
  let Q (x : ℕ) := (scaleL x)^2
  let m (x : ℕ) := (numberLabels ε (scaleL x):ℝ)
  let D (x : ℕ) := (relaxedPublishedCount ε C x:ℝ)/((x:ℝ)-m x)
  change Tendsto (fun x : ℕ => Real.log (D x)/Q x) atTop (𝓝 (-(ε/4)))
  have hq : ∀ᶠ x : ℕ in atTop, 0<Q x := scale_sq_goes_atTop.eventually_gt_atTop 0
  have HP : ∀ᶠ x : ℕ in atTop, 0<A x := by
    filter_upwards [reduced_window_exp_bounds hε hmert 1 (by norm_num),
      boundary_count_negligible hε (ε/4+3), window_numberLabels_eventually ε hε,
      hq,eventually_gt_atTop (1:ℕ)] with x hr he hm hQ hx
    have Hc := (published_count_comparison ε C x hm).1
    have Hx : (0:ℝ)<x := Nat.cast_pos.mpr (by omega)
    have Hc' : (relaxedCount ε C x:ℝ) ≤ (relaxedPublishedCount ε C x:ℝ) +
      ((numberLabels ε (scaleL x)+2:ℕ):ℝ) := by
      exact_mod_cast Hc.trans (Nat.add_le_add_left (by omega) _)
    have HD := div_le_div_of_nonneg_right Hc' Hx.le
    rw [add_div] at HD
    have he' : Real.exp (-(ε/4+3)*(scaleL x)^2) <
      Real.exp (-(ε/4+2*1)*(scaleL x)^2) := Real.exp_lt_exp.mpr (by
        change 0<(scaleL x)^2 at hQ
        linarith only [hQ])
    change 0<(relaxedPublishedCount ε C x:ℝ)/x
    linarith only [hr.2.1,he,he',HD]
  apply log_rate_squeeze D Q ε
  intro δ hδ
  have hrate := exp_loss_eventually HP hq (rate_published_relaxation hε hmert) δ hδ
  filter_upwards [HP,hq,hrate,boundary_count_negligible hε 1,
    scale_sq_goes_atTop.eventually_ge_atTop (Real.log 2),
    scale_sq_goes_atTop.eventually_ge_atTop (Real.log 2/δ),eventually_gt_atTop (1:ℕ)]
    with x hA hQ hr he hQ2 hQδ hx
  have HX : (0:ℝ)<x := Nat.cast_pos.mpr (by omega)
  have HM : m x≤(x:ℝ)/2 := by
    have hb : ((numberLabels ε (scaleL x)+2:ℕ):ℝ)/(x:ℝ)≤(1/2:ℝ) := by
      apply he.trans
      rw [show -(1:ℝ)*(scaleL x)^2=-(scaleL x)^2 by ring,Real.exp_neg]
      rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num : (0:ℝ)<1/2)]
      have HF := Real.exp_le_exp.mpr hQ2
      rw [Real.exp_log (by norm_num : (0:ℝ)<2)] at HF
      rw [show (1/2:ℝ)⁻¹=2 by norm_num]
      exact HF
    have HB := (div_le_iff₀ HX).mp hb
    dsimp [m]
    push_cast only [Nat.cast_add,Nat.cast_ofNat] at HB
    linarith only [HB]
  have Hm0 : 0≤m x := Nat.cast_nonneg _
  have HPd : 0<(x:ℝ)-m x := by linarith
  have HXD : A x≤D x ∧ D x≤2*A x := by
    change (relaxedPublishedCount ε C x:ℝ)/x≤
      (relaxedPublishedCount ε C x:ℝ)/((x:ℝ)-m x) ∧
      (relaxedPublishedCount ε C x:ℝ)/((x:ℝ)-m x)≤
        2*((relaxedPublishedCount ε C x:ℝ)/x)
    constructor
    · exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) HPd (sub_le_self _ Hm0)
    · rw [← mul_div_assoc]
      apply (div_le_div_iff₀ HPd HX).mpr
      nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (relaxedPublishedCount ε C x))
        (show 0≤(x:ℝ)-2*m x by linarith only [HM])]
  have h2 : (2:ℝ)≤Real.exp (δ*Q x) := by
    have h := (div_le_iff₀ hδ).mp hQδ
    rw [← Real.exp_log (by norm_num : (0:ℝ)<2)]
    exact Real.exp_le_exp.mpr (by change Real.log 2≤δ*(scaleL x)^2;linarith only [h])
  refine ⟨hQ,?_,?_⟩
  · apply le_trans _ (hr.1.trans HXD.1)
    exact Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hδ.le hQ.le])
  · apply HXD.2.trans _
    calc
      _ ≤ 2*Real.exp ((-(ε/4)+δ)*Q x) := mul_le_mul_of_nonneg_left hr.2 (by norm_num)
      _ ≤ Real.exp (δ*Q x)*Real.exp ((-(ε/4)+δ)*Q x) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ ≤ _ := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hδ.le hQ.le])

#print axioms published_proportion_rate
end OSP.Erdos413
