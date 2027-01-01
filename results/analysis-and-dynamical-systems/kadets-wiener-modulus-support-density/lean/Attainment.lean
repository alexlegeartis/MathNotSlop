import Compose
open scoped ENNReal BigOperators
open Filter Set Topology Finset MeasureTheory
namespace KMW
noncomputable section

/-- Rotation on the actual circle. -/
def rotCirc (u v : Circ) : Circ := ⟨rot u (v:ℂ),by rw [Metric.mem_sphere,dist_zero_right,rot_norm,circ_norm]⟩
lemma rotCirc_cont (u : Circ) : Continuous (rotCirc u) := ((rot_analytic u).continuous.comp continuous_subtype_val).subtype_mk _
lemma rotCirc_meas (u : Circ) : Measurable (rotCirc u) := (rotCirc_cont u).measurable

def rotMeasure (μ : Measure Circ) (u : Circ) : Measure Circ := μ.map (rotCirc u)
instance rotProbability (μ : Measure Circ) [IsProbabilityMeasure μ] (u : Circ) : IsProbabilityMeasure (rotMeasure μ u) :=
  μ.isProbabilityMeasure_map (rotCirc_meas u).aemeasurable
lemma rot_moments (μ : Measure Circ) [IsProbabilityMeasure μ] (u : Circ) (n : ℕ) :
    moments (rotMeasure μ u) n=(u:ℂ)^(n+1)*moments μ n := by
  unfold moments rotMeasure
  rw [integral_map (rotCirc_meas u).aemeasurable (f:=fun v : Circ => (v:ℂ)^(n+1)) ((continuous_subtype_val.pow _).aestronglyMeasurable)]
  change (∫ v : Circ,((u:ℂ)*(v:ℂ))^(n+1) ∂μ)=_
  simp only [mul_pow,integral_const_mul]
lemma rot_raj (μ : Measure Circ) [IsProbabilityMeasure μ] (u : Circ) (h : Rajchman μ) :
    Rajchman (rotMeasure μ u) := by
  unfold Rajchman at *
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have H := tendsto_zero_iff_norm_tendsto_zero.mp h
  convert H using 1
  funext n; rw [rot_moments,norm_mul,norm_pow,circ_norm,one_pow,one_mul]

lemma value_meas (b : Coeff) : Measurable (fun u : Circ=>value b (u:ℂ)) := by
  unfold value
  exact Measurable.tsum (fun n => (continuous_const.mul (continuous_subtype_val.pow (n+1))).measurable)

-- VI-2252 support lemma, independently compiled here.
theorem support_of_peak (μ : Measure Circ) [IsProbabilityMeasure μ]
    (hμ : Rajchman μ) (b : Coeff) (w : ℂ) (hw : w ≠ 0)
    (bound : ∀ z ∈ odisk, ‖value b z‖ ≤ ‖w‖)
    (peak : ∀ᵐ u : Circ ∂μ, value b (u : ℂ) = w) : ModSupport b := by
  have he : pairing b (momSeq μ) = w := by
    rw [pairing_moments μ b, integral_congr_ae (g := fun _ => w) peak]
    simp
  constructor
  · intro hb
    subst b
    apply hw
    rw [← he]
    simp [pairing]
  · refine ⟨momSeq μ, rajchman_mem μ hμ, ?_⟩
    rw [he]
    exact body_bound_from_disk b ‖w‖ bound

theorem modulus_support_dense (priorC : CantorInput) (priorA : CauchyAnalyticInput)
    (priorB : BernsteinInput) (priorP : PolynomialPeakInput) :
    ∀ b : Coeff, ∀ ε>0, ∃ q : Coeff, ModSupport q ∧ ‖q-b‖<ε := by
  intro b ε hε
  obtain ⟨p,N,hp,hpn⟩ := trunc_nonzero_approx b (show 0<ε/2 by positivity)
  obtain ⟨u,hup,hbound⟩ := priorP p N hp
  obtain ⟨L,hL,hCantor⟩ := priorC
  obtain ⟨J,hJ,hBern⟩ := priorB
  let T := 1+C1 L+J*polC p N*C1 L
  have hT : 0<T := by dsimp [T]; positivity [C1_pos hL,polC_nonneg p N]
  let η := min 1 (ε/2)
  have hη : 0<η := lt_min (by norm_num) (by positivity)
  let δ := min (1/10) ((η/(2*T))^(1/α))
  have hdpos : 0<δ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hd10 : δ≤1/10 := min_le_left _ _
  have hd1 : δ≤1 := hd10.trans (by norm_num)
  have hsmall : T*c δ<η := by
    have H := Real.rpow_le_rpow hdpos.le (min_le_right (1/10) ((η/(2*T))^(1/α))) αpos.le
    rw [←Real.rpow_mul (by positivity : 0≤η/(2*T)),show (1/α)*α=1 by norm_num [α],Real.rpow_one] at H
    have HH := mul_le_mul_of_nonneg_left H hT.le
    have he : T*(η/(2*T))=η/2 := by field_simp [hT.ne']
    rw [he] at HH
    unfold c
    nlinarith
  have hE : C1 L*c δ≤1 := by
    have h := mul_le_mul_of_nonneg_right (show C1 L≤T by dsimp [T]; nlinarith [mul_nonneg (mul_nonneg hJ.le (polC_nonneg p N)) (C1_pos hL).le]) (cpos hdpos).le
    exact h.trans ((hsmall.trans_le (min_le_left 1 (ε/2))).le)
  have hJsmall : J*(polC p N*(C1 L*c δ))<ε/2 := by
    have h := mul_le_mul_of_nonneg_right (show J*polC p N*C1 L≤T by dsimp [T]; linarith [C1_pos hL]) (cpos hdpos).le
    calc
      _ = J*polC p N*C1 L*c δ := by ring
      _ ≤ T*c δ := h
      _ < η := hsmall
      _ ≤ _ := min_le_right _ _
  obtain ⟨D⟩ := hCantor δ hdpos hd10
  have hHB := pol_gap_HB p N hE (F_small D u hdpos hd1 hL)
  have hAn : DifferentiableOn ℂ (fun z=>pol p N (F D u z)-pol p N z) odisk :=
    ((pol_analytic p N).differentiableOn.comp (F_analytic D u hdpos hd1 priorA) (fun _ _=>Set.mem_univ _)).sub (pol_analytic p N).differentiableOn
  obtain ⟨r,hr,hrn⟩ := hBern (fun z=>pol p N (F D u z)-pol p N z) (polC p N*(C1 L*c δ))
    (by exact mul_nonneg (polC_nonneg p N) (mul_nonneg (C1_pos hL).le (cpos hdpos).le)) (by rw [F_zero D u hdpos hd1,sub_self]) hAn hHB
  let q := trunc p N+r
  have hqval (z : ℂ) (hz : z∈disk) : value q z=pol p N (F D u z) := by
    unfold q; rw [value_add _ _ hz,trunc_value p N hz,hr z hz]; ring
  letI : IsProbabilityMeasure D.μ := D.prob
  letI : IsProbabilityMeasure (rotMeasure D.μ u) := rotProbability D.μ u
  have hqpeak : ∀ᵐ v : Circ ∂rotMeasure D.μ u,value q (v:ℂ)=pol p N (u:ℂ) := by
    apply (ae_map_iff (rotCirc_meas u).aemeasurable (measurableSet_eq_fun (value_meas q) measurable_const)).mpr
    filter_upwards [D.support] with v hv
    change value q (rot u (v:ℂ))=_
    rw [hqval _ (rot_disk u (by rw [disk,mem_setOf_eq,circ_norm])),F_peak D u hdpos hd1 hv]
  have hqbound (z : ℂ) (hz : z∈odisk) : ‖value q z‖≤‖pol p N (u:ℂ)‖ := by
    rw [hqval z (odisk_to_disk hz)]
    exact hbound _ (F_disk D u hdpos hd1 (odisk_to_disk hz))
  have hmod := support_of_peak (rotMeasure D.μ u) (rot_raj D.μ u D.raj) q (pol p N u) (norm_pos_iff.mp hup) hqbound hqpeak
  refine ⟨q,hmod,?_⟩
  have hsmallr := hrn.trans_lt hJsmall
  have H := norm_add_le (trunc p N-b) r
  have he : q-b=trunc p N-b+r := by dsimp [q]; abel
  rw [he]
  linarith
end
end KMW
#print axioms KMW.near_identity
#print axioms KMW.modulus_support_dense
#print axioms KMW.rajchman_mem
#print axioms KMW.support_of_peak
