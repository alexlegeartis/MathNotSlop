import SmoothBase

noncomputable section
open MeasureTheory Set Filter Matrix
open scoped BigOperators ENNReal NNReal Topology
namespace Haddad
local instance (P : Prop) : Decidable P := Classical.propDecidable P
variable {n : ℕ}
lemma sigma_finite (n : ℕ) : IsFiniteMeasure (sigma n) := by
  have hsub : {x : V n | radius x < 1} ⊆ Metric.closedBall (0:V n) 1 := by
    intro x hx; rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1)]
    intro i; exact (radius_coord x i).trans hx.le
  haveI : IsFiniteMeasure ((volume : Measure (V n)).restrict {x | radius x<1}) :=
    isFiniteMeasure_restrict.mpr ((measure_mono hsub).trans_lt measure_closedBall_lt_top).ne
  haveI : IsFiniteMeasure (Measure.map direction ((volume : Measure (V n)).restrict {x | radius x<1})) := inferInstance
  exact Measure.smul_finite _ (ENNReal.natCast_ne_top n)
lemma sigma_unit [Nonempty (Fin n)] : UnitMeasure (sigma n) := by
  unfold sigma UnitMeasure
  apply Measure.ae_smul_measure _ (n:ℝ≥0∞)
  rw [ae_map_iff measurable_direction.aemeasurable (measurableSet_eq_fun continuous_radius.measurable measurable_const)]
  have hz : ∀ᵐ x : V n ∂(volume : Measure (V n)), x≠0 := ae_iff.mpr (by simp)
  filter_upwards [ae_restrict_of_ae hz] with x hx
  exact direction_radius hx

lemma dot_axis (x : V n) (i : Fin n) : dotProduct x (axis i) = x i := by
  simp [dotProduct, axis, mul_ite]
lemma abs_dot_active {u : V n} {i : Fin n} (hu : u∈active i) (x : V n) :
    |dotProduct x (tg u)| = |x i| := by
  rw [tg_active hu, dotProduct_smul, smul_eq_mul, dot_axis, abs_mul]
  split <;> norm_num

def delta (n : ℕ) [Nonempty (Fin n)] (p : ℝ) : ℝ := (mass (n:=n)) * (1/(n:ℝ))^p
lemma delta_pos (hn : 0<n) [Nonempty (Fin n)] (p : ℝ) : 0 < delta n p := by
  unfold delta; exact mul_pos mass_pos (Real.rpow_pos_of_pos (by positivity) _)
lemma tent_Q_floor (lip : LipSobolev n) (hn : 0<n) [Nonempty (Fin n)] {p : ℝ} (hp : 1≤p)
    {x : V n} (hx : radius x=1) : delta n p ≤ GQ volume (tg : V n → V n) p x := by
  obtain ⟨i,hi⟩ := (IsGreatest.pi_norm x).1
  change ‖x i‖ = ‖x‖ at hi
  rw [Real.norm_eq_abs] at hi
  have hs : ∑ j : Fin n, (x j)^2 ≤ (n:ℝ)*|x i| := by
    calc
      _ ≤ ∑ j : Fin n, |x i| := Finset.sum_le_sum fun j _ => by
        have hj := radius_coord x j; rw [hx] at hj
        have hh : |x j|≤|x i| := by rw [hi]; exact norm_le_pi_norm x j
        have hj0 := abs_nonneg (x j)
        nlinarith [sq_abs (x j)]
      _ = _ := by simp
  rw [← radius_sq,hx,one_pow] at hs
  have hi' : 1/(n:ℝ)≤|x i| := (div_le_iff₀ (by exact_mod_cast hn)).mpr (by linarith)
  have ht := tent_sobolev lip hp
  have hgi := GQ_integrable tg p tg_measurable (by linarith) ht.gi x
  have hin : Integrable ((active i).indicator (fun _ : V n => |x i|^p)) volume :=
    (integrableOn_const (active_measure_lt_top i).ne).integrable_indicator (active_open i).measurableSet
  calc
    delta n p ≤ mass * |x i|^p := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hi' (by linarith)) mass_pos.le
    _ = ∫ u, (active i).indicator (fun _ : V n => |x i|^p) u := by
      rw [integral_indicator_const _ (active_open i).measurableSet,mass_eq i,smul_eq_mul]
    _ ≤ _ := by
      unfold GQ
      apply integral_mono hin hgi
      intro u; by_cases h : u∈active i
      · rw [indicator_of_mem h]
        change |x i|^p ≤ |dotProduct x (tg u)|^p
        rw [abs_dot_active h]
      · rw [indicator_of_notMem h]; exact Real.rpow_nonneg (abs_nonneg _) _

lemma GQ_tendsto_unit {G : ℕ → V n → V n} {g : V n → V n}
    (hG : ∀ k, BoundedGrad (G k)) (hg : BoundedGrad g) {p : ℝ} (hp : 1 ≤ p)
    (hGi : ∀ k, Integrable (weight (G k) p) volume) (hgi : Integrable (weight g p) volume)
    (hc : ∀ᵐ x ∂volume, Tendsto (fun k => G k x) atTop (𝓝 (g x))) {x : V n} (hx : radius x=1) :
    Tendsto (fun k => GQ volume (G k) p x) atTop (𝓝 (GQ volume g p x)) := by
  have hE := (error_tendsto hG hg hc).const_mul (p*(n:ℝ)^(p-1)*(n:ℝ))
  rw [mul_zero] at hE
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hE
  exact GQ_uniform_bound (hG k) hg hp (hGi k) hgi hx

lemma SI_measurable {g : V n → V n} (hg : Measurable g) {p : ℝ} (hp : 0<p) :
    Measurable (fun x => GQ volume g p x ^ (-(n:ℝ)/p)) := by
  have he : (fun x => GQ volume g p x ^ (-(n:ℝ)/p)) = fun x => (GQ volume g p x ^ ((n:ℝ)/p))⁻¹ := by
    funext x; rw [neg_div, Real.rpow_neg (GQ_nonneg _ _ _)]
  rw [he]
  exact ((Real.continuous_rpow_const (by positivity)).measurable.comp (GQ_measurable hg hp.le)).inv

lemma SI_tent_tendsto {G : ℕ → V n → V n} (hG : ∀ k, BoundedGrad (G k))
    (lip : LipSobolev n) {p : ℝ} (hp : 1≤p) (hn : 0<n) [Nonempty (Fin n)]
    (hGi : ∀ k, Integrable (weight (G k) p) volume)
    (hc : ∀ᵐ x ∂volume, Tendsto (fun k => G k x) atTop (𝓝 (tg x))) :
    Tendsto (fun k => SI (G k) p) atTop (𝓝 (SI (tg : V n → V n) p)) := by
  haveI := sigma_finite n
  have hgi := (tent_sobolev lip hp).gi
  have hδ : 0 < delta n p := delta_pos hn p
  have hp0 : 0<p := by linarith
  have hE := (error_tendsto hG tg_bounded hc).const_mul (p*(n:ℝ)^(p-1)*(n:ℝ))
  rw [mul_zero] at hE
  have hEvt := hE.eventually_lt_const (show (0:ℝ)<delta n p/2 by positivity)
  have hfloor : ∀ᶠ k in atTop, ∀ x : V n, radius x=1 → delta n p/2 ≤ GQ volume (G k) p x := by
    filter_upwards [hEvt] with k hk x hx
    have hb := GQ_uniform_bound (hG k) tg_bounded hp (hGi k) hgi hx
    have hl := tent_Q_floor lip hn hp hx
    have hab := neg_abs_le (GQ volume (G k) p x-GQ volume tg p x)
    linarith
  unfold SI
  apply tendsto_integral_filter_of_dominated_convergence (bound:=fun _ => (delta n p/2)^(-(n:ℝ)/p))
  · exact Filter.Eventually.of_forall fun k => (SI_measurable (hG k).gm hp0).aestronglyMeasurable
  · filter_upwards [hfloor] with k hk
    filter_upwards [sigma_unit (n:=n)] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (GQ_nonneg _ _ _) _)]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (hk x hx) (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) hp0.le)
  · exact integrable_const _
  · filter_upwards [sigma_unit (n:=n)] with x hx
    have hQ := GQ_tendsto_unit hG tg_bounded hp hGi hgi hc hx
    have hl := tent_Q_floor lip hn hp hx
    exact hQ.rpow_const (Or.inl (hδ.trans_le hl).ne')

lemma radius_norm_bound (v : V n) (hv : ‖v‖ ≤ 1) : radius v ≤ Real.sqrt n := by
  unfold radius; apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _i : Fin n, (1:ℝ) := Finset.sum_le_sum fun i _ => by
      have hi : |v i|≤1 := (norm_le_pi_norm v i).trans hv
      nlinarith [sq_abs (v i), abs_nonneg (v i)]
    _ = _ := by simp

lemma det_common_bound (had : HadamardBound n) {g : V n → V n} (hg : BoundedGrad g) {p : ℝ} (hp : 0<p)
    (v : Fin n → V n) : ‖detAbs (fun j => g (v j)) ^ p‖ ≤
      (Metric.closedBall (0 : Fin n → V n) 2).indicator (fun _ => ((Real.sqrt n)^n)^p) v := by
  by_cases hv : v∈Metric.closedBall (0 : Fin n → V n) 2
  · rw [indicator_of_mem hv, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (detAbs_nonneg _) _)]
    apply Real.rpow_le_rpow (detAbs_nonneg _) _ hp.le
    exact (had _).trans (by
      calc
        (∏ i : Fin n, radius (g (v i))) ≤ ∏ _i : Fin n, Real.sqrt n :=
          Finset.prod_le_prod (fun _ _ => radius_nonneg _) fun i _ => radius_norm_bound _ (hg.gb _)
        _ = _ := by simp)
  · rw [indicator_of_notMem hv]
    have he : ∃ i : Fin n, v i∉Metric.closedBall (0:V n) 2 := by
      by_contra! h
      apply hv
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤2)]
      intro i; simpa [Metric.mem_closedBall,dist_zero_right] using h i
    obtain ⟨i,hi⟩ := he
    have hz : (∏ j : Fin n, radius (g (v j)))=0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hg.gs _ hi]; exact radius_eq_zero.mpr rfl)
    have hd := had (fun j => g (v j)); rw [hz] at hd
    have hzero := le_antisymm hd (detAbs_nonneg _)
    simp [hzero,Real.zero_rpow hp.ne']

lemma GD_tendsto (had : HadamardBound n) {G : ℕ → V n → V n} {g : V n → V n}
    (hG : ∀ k, BoundedGrad (G k)) (hg : BoundedGrad g) {p : ℝ} (hp : 0<p)
    (hc : ∀ᵐ x ∂volume, Tendsto (fun k => G k x) atTop (𝓝 (g x))) :
    Tendsto (fun k => GD volume (G k) p) atTop (𝓝 (GD volume g p)) := by
  let ν := Measure.pi (fun _ : Fin n => (volume : Measure (V n)))
  have hme : ∀ k, AEStronglyMeasurable (fun v : Fin n → V n => detAbs (fun i => G k (v i)) ^ p) ν := by
    intro k
    exact (((Real.continuous_rpow_const hp.le).comp continuous_detAbs).measurable.comp
      (measurable_pi_lambda _ fun j => (hG k).gm.comp (measurable_pi_apply j))).aestronglyMeasurable
  have htu : ∀ᵐ v : Fin n → V n ∂ν, ∀ j, Tendsto (fun k => G k (v j)) atTop (𝓝 (g (v j))) :=
    ae_all_iff.mpr fun j => (Measure.tendsto_eval_ae_ae (μ:=fun _ : Fin n => (volume : Measure (V n))) (i:=j)) hc
  change Tendsto (fun k => ∫ v : Fin n → V n, detAbs (fun i => G k (v i))^p ∂ν) atTop
    (𝓝 (∫ v : Fin n → V n, detAbs (fun i => g (v i))^p ∂ν))
  apply tendsto_integral_of_dominated_convergence (bound:=(Metric.closedBall (0:Fin n→V n) 2).indicator (fun _=>((Real.sqrt n)^n)^p)) hme
  · exact (integrableOn_const (by change (volume : Measure (Fin n→V n)) _ ≠ ∞; exact measure_closedBall_lt_top.ne)).integrable_indicator measurableSet_closedBall
  · exact fun k => Filter.Eventually.of_forall (det_common_bound had (hG k) hp)
  · filter_upwards [htu] with v hv
    exact ((Real.continuous_rpow_const hp.le).comp continuous_detAbs).continuousAt.tendsto.comp (tendsto_pi_nhds.mpr hv)

end Haddad
