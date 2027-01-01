import Uniform
open Set Finset Filter MeasureTheory Topology
noncomputable section
namespace RS
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem avg_meas {D : ℕ→RV Ω} (hD : ∀ i, Measurable (D i)) (n : ℕ) :
    Measurable (avgRV n D) := by rw [avgRV_eq]; exact measurable_const.mul (sumRV_meas hD n)
theorem avg_int {D : ℕ→RV Ω} (hD : ∀ i, Integrable (D i) μ) (n : ℕ) :
    Integrable (avgRV n D) μ := by rw [avgRV_eq]; exact (sumRV_int hD n).const_mul _

theorem avg_abs_le {D : ℕ→RV Ω} (hD : ∀ i, Integrable (D i) μ) {n : ℕ} (hn : 0<n) :
    ex μ (fun w=>|avgRV n D w|)≤(∑ i∈range n,ex μ (fun w=>|D i w|))/n := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have H := ex_mono (avg_int hD n).abs
    ((sumRV_int (fun i=>(hD i).abs) n).const_mul (n:ℝ)⁻¹)
    (Eventually.of_forall fun w=>by
      change |sumN n (fun i=>D i w)/(n:ℝ)|≤(n:ℝ)⁻¹*sumN n (fun i=>|D i w|)
      rw [abs_div,abs_of_pos hn',div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) (inv_nonneg.mpr hn'.le))
  change ex μ (fun w=>|avgRV n D w|)≤ex μ (fun w=>(n:ℝ)⁻¹*(∑ i∈range n,|D i w|)) at H
  rw [ex_scale,ex_sum _ _ (fun i _=>(hD i).abs),←div_eq_inv_mul] at H
  exact H

theorem ex_abs_le_sqrt [IsProbabilityMeasure μ] {f : RV Ω} (hf : SqInt μ f) :
    ex μ (fun w=>|f w|)≤Real.sqrt (sqMom μ f) := by
  have H := cs_abs hf (sqInt_const (μ:=μ) 1)
  simpa only [abs_one,mul_one,sqMom,one_pow,ex_const,Real.sqrt_one] using H

theorem stationary_wlln [IsProbabilityMeasure μ] (hCE : BoundedCE μ) {H : Hist Ω}
    {D : ℕ→RV Ω} (hD : MDS μ H D) (hLaw : SameLaw μ D) :
    ∀ ε : ℝ,0<ε → ∀ᶠ n : ℕ in atTop,0<n ∧ ex μ (fun w=>|avgRV n D w|)≤ε := by
  intro ε he
  obtain ⟨L,hL⟩ := ((tendsto_order.1 (tail_L1 (hD.meas 0) (hD.int 0))).2 (ε/8) (by positivity)).exists
  obtain ⟨T⟩ := centeredTrunc_exists hCE hD (L:=(L:ℝ)) (by positivity)
  have hA := T.A_mds hD (by positivity)
  have hE := hD.sub hA
  have hASq (i : ℕ) : SqInt μ (T.A i) :=
    sqInt_bounded (hA.meas i) (by positivity) (Eventually.of_forall (T.A_bound (by positivity) i))
  have hErr (i : ℕ) : ex μ (fun w=>|D i w-T.A i w|)≤ε/4 := by
    refine (T.error_L1 hD (by positivity) i).trans ?_
    have H := law_tail1 hD.meas hLaw L i
    rw [H]
    linarith
  let C := (2*(L:ℝ))^2
  have hC : 0≤C := by positivity
  filter_upwards [eventually_gt_atTop (0:ℕ),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4*C/ε^2))] with n hn hN
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hEavg : ex μ (fun w=>|avgRV n (fun i w=>D i w-T.A i w) w|)≤ε/4 := by
    refine (avg_abs_le hE.int hn).trans ?_
    apply (div_le_iff₀ hn').2
    have H := sum_le_sum (s:=range n) (fun i _=>hErr i)
    simpa [sum_const,card_range,nsmul_eq_mul,mul_comm] using H
  have hAavgSq : sqMom μ (avgRV n T.A)≤C/n := by
    rw [square_avg hA hASq]
    apply (div_le_iff₀ (sq_pos_of_pos hn')).2
    have H : ∑ i∈range n,sqMom μ (T.A i)≤n*C := by
      have H' := sum_le_sum (s:=range n) (fun i _=>bounded_mom (μ:=μ)
        (hA.meas i) (by positivity : 0≤2*(L:ℝ)) (Eventually.of_forall (T.A_bound (by positivity) i)))
      simpa only [C,sum_const,card_range,nsmul_eq_mul] using H'
    simpa [div_eq_mul_inv,pow_two,hn'.ne',mul_assoc,mul_comm,mul_left_comm] using H
  have HC : C/n≤(ε/2)^2 := by
    apply (div_le_iff₀ hn').2
    have H := (div_le_iff₀ (sq_pos_of_pos he)).1 hN
    nlinarith
  have hAavg : ex μ (fun w=>|avgRV n T.A w|)≤ε/2 := by
    refine (ex_abs_le_sqrt (sqInt_avgRV hASq n)).trans ?_
    exact (Real.sqrt_le_sqrt (hAavgSq.trans HC)).trans_eq (Real.sqrt_sq (by positivity))
  have hErrDef : avgRV n (fun i w=>D i w-T.A i w)=(fun w=>avgRV n D w-avgRV n T.A w) := avgRV_sub n D T.A
  rw [hErrDef] at hEavg
  have G := ex_mono (avg_int hD.int n).abs
    (((avg_int hD.int n).sub (avg_int hA.int n)).abs.add (avg_int hA.int n).abs)
    (Eventually.of_forall fun w=>by
      change |avgRV n D w|≤|avgRV n D w-avgRV n T.A w|+|avgRV n T.A w|
      calc
        _ = |avgRV n D w-avgRV n T.A w+avgRV n T.A w| := by rw [sub_add_cancel]
        _ ≤ _ := abs_add_le _ _)
  change ex μ (fun w=>|avgRV n D w|)≤ex μ (fun w=>|avgRV n D w-avgRV n T.A w|+|avgRV n T.A w|) at G
  rw [ex_add (f:=fun w=>|avgRV n D w-avgRV n T.A w|) ((avg_int hD.int n).sub (avg_int hA.int n)).abs (avg_int hA.int n).abs] at G
  exact ⟨hn,by linarith⟩

theorem markov_abs [IsFiniteMeasure μ] {f : RV Ω} (hf : Measurable f) (hi : Integrable f μ)
    {δ : ℝ} (hδ : 0<δ) : μ.real {w | δ < |f w| }≤ex μ (fun w=>|f w|)/δ := by
  let s : Set Ω := {w | δ < |f w| }
  have hs : MeasurableSet s := by simpa only [s,Real.norm_eq_abs] using
    (measurableSet_lt measurable_const hf.norm : MeasurableSet {w | δ<‖f w‖})
  have H := ex_mono ((integrable_const δ).indicator hs) hi.abs
    (Eventually.of_forall fun w=>by
      by_cases hw : w∈s
      · rw [indicator_of_mem hw]; exact le_of_lt hw
      · rw [indicator_of_notMem hw]; exact abs_nonneg _)
  rw [ex,integral_indicator_const _ hs,smul_eq_mul] at H
  exact (le_div_iff₀ hδ).2 H

theorem wlln_small_bad [IsProbabilityMeasure μ] (hCE : BoundedCE μ) {H : Hist Ω}
    {D : ℕ→RV Ω} (hD : MDS μ H D) (hLaw : SameLaw μ D) {δ η : ℝ} (hδ : 0<δ) (hη : 0<η) :
    ∀ᶠ n in atTop,0<n ∧ μ.real {w | δ < |avgRV n D w| }≤η := by
  filter_upwards [stationary_wlln hCE hD hLaw (δ*η) (by positivity)] with n hn
  refine ⟨hn.1,(markov_abs (avg_meas hD.meas n) (avg_int hD.int n) hδ).trans ?_⟩
  apply (div_le_iff₀ hδ).2
  simpa only [mul_comm] using hn.2

end RS
