import Anchor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.WithDensity
open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal Interval

namespace DLS
noncomputable section
set_option maxHeartbeats 1500000

abbrev Data (k : ℕ) := Fin k × ℝ
def BoundedData {k : ℕ} (μ : Measure (Data k)) : Prop :=
  ∃ B : ℝ, 0≤B ∧ ∀ᵐ p ∂μ, |p.2|≤B
def BoundedReal (ν : Measure ℝ) : Prop :=
  ∃ B : ℝ, 0≤B ∧ ∀ᵐ s ∂ν, |s|≤B
def PopEval {k : ℕ} (F : Fin k → ℝ → ℝ) (μ : Measure (Data k)) (t : ℝ) : ℝ :=
  ∫ p, F p.1 (p.2+t) ∂μ
def PopPred {k : ℕ} (F G : Fin k → ℝ → ℝ) (UV : (ℝ → ℝ) × (ℝ → ℝ)) : Prop :=
  ∃ μ : Measure (Data k), IsFiniteMeasure μ ∧ BoundedData μ ∧
    UV.1=PopEval F μ ∧ UV.2=PopEval G μ
lemma cont_data {k : ℕ} {F : Fin k → ℝ → ℝ} (hF : ∀ i, Continuous (F i)) (t : ℝ) :
    Continuous (fun p : Data k => F p.1 (p.2+t)) :=
  continuous_prod_of_discrete_left.mpr fun i => (hF i).comp (continuous_id.add continuous_const)
lemma data_integrable {k : ℕ} {F : Fin k → ℝ → ℝ} (hF : ∀ i, Continuous (F i))
    (μ : Measure (Data k)) [IsFiniteMeasure μ] (hμ : BoundedData μ) (t : ℝ) :
    Integrable (fun p : Data k => F p.1 (p.2+t)) μ := by
  obtain ⟨B,hB,h⟩ := hμ
  let T : Set (Data k) := (univ : Set (Fin k)) ×ˢ Icc (-B) B
  have hc : IsCompact T := isCompact_univ.prod isCompact_Icc
  have hcont := (cont_data hF t).norm
  obtain ⟨M,hM⟩ := hc.bddAbove_image hcont.continuousOn
  apply Integrable.mono (integrable_const M) (cont_data hF t).aestronglyMeasurable
  filter_upwards [h] with p hp
  have H := hM (mem_image_of_mem (fun p : Data k => ‖F p.1 (p.2+t)‖) (show p∈T from ⟨mem_univ _,abs_le.mp hp⟩))
  exact H.trans (le_abs_self _)
lemma pop_atom {k : ℕ} (F G : Fin k → ℝ → ℝ) (hF : ∀ i, Continuous (F i)) (hG : ∀ i, Continuous (G i)) (i : Fin k) (s : ℝ) :
    PopPred F G (fun t => F i (s+t),fun t => G i (s+t)) := by
  let p : Data k := (i,s)
  refine ⟨Measure.dirac p, inferInstance, ⟨|s|,abs_nonneg _,?_⟩, ?_, ?_⟩
  · rw [ae_dirac_eq]; simp [p]
  · funext t
    unfold PopEval
    rw [integral_dirac]
  · funext t
    unfold PopEval
    rw [integral_dirac]
lemma data_smul_add {k : ℕ} {μ ν : Measure (Data k)} (hμ : BoundedData μ) (hν : BoundedData ν)
    (a b : ℝ≥0∞) : BoundedData (a • μ + b • ν) := by
  obtain ⟨M,hM,h1⟩ := hμ
  obtain ⟨N,hN,h2⟩ := hν
  refine ⟨max M N,le_trans hM (le_max_left _ _),?_⟩
  rw [ae_add_measure_iff]
  constructor
  · apply Measure.ae_mono' (Measure.smul_absolutelyContinuous (μ:=μ) (c:=a))
    exact h1.mono fun p h => h.trans (le_max_left _ _)
  · apply Measure.ae_mono' (Measure.smul_absolutelyContinuous (μ:=ν) (c:=b))
    exact h2.mono fun p h => h.trans (le_max_right _ _)
lemma pop_cone {k : ℕ} {F G : Fin k → ℝ → ℝ} (hF : ∀ i, Continuous (F i)) (hG : ∀ i, Continuous (G i)) :
    ConeClosed (PopPred F G) := by
  intro U V W Z hUV hWZ a b ha hb
  obtain ⟨μ,hμ,hM,rfl,rfl⟩ := hUV
  obtain ⟨ν,hν,hN,rfl,rfl⟩ := hWZ
  letI : IsFiniteMeasure μ := hμ
  letI : IsFiniteMeasure ν := hν
  let α := ENNReal.ofReal a
  let β := ENNReal.ofReal b
  letI : IsFiniteMeasure (α • μ) := μ.smul_finite (by simp [α])
  letI : IsFiniteMeasure (β • ν) := ν.smul_finite (by simp [β])
  refine ⟨α • μ+β • ν,inferInstance,data_smul_add hM hN α β,?_ ,?_⟩
  all_goals
    funext t
    unfold PopEval
    rw [integral_add_measure ( (data_integrable (by assumption) μ hM t).smul_measure (by simp [α]))
      ((data_integrable (by assumption) ν hN t).smul_measure (by simp [β]))]
    rw [integral_smul_measure,integral_smul_measure]
    simp [α,β,ENNReal.toReal_ofReal ha.le,ENNReal.toReal_ofReal hb.le,smul_eq_mul]
lemma pop_shift {k : ℕ} {F G : Fin k → ℝ → ℝ}
    (hF : ∀ i, Continuous (F i)) (hG : ∀ i, Continuous (G i))
    {U V : ℝ → ℝ} (hP : PopPred F G (U,V)) (s : ℝ) :
    PopPred F G (fun t => U (s+t),fun t => V (s+t)) := by
  obtain ⟨μ,hμ,hM,rfl,rfl⟩ := hP
  letI : IsFiniteMeasure μ := hμ
  let φ : Data k → Data k := fun p => (p.1,p.2+s)
  have hc : Continuous φ := continuous_fst.prodMk (continuous_snd.add continuous_const)
  have hm := hc.measurable
  let ν := Measure.map φ μ
  have hν : IsFiniteMeasure ν := inferInstance
  obtain ⟨M,hM,h⟩ := hM
  have hbound : BoundedData ν := by
    refine ⟨M+|s|,by positivity,?_⟩
    rw [ae_map_iff hm.aemeasurable (measurableSet_le (continuous_snd.abs.measurable) measurable_const)]
    exact h.mono fun p hp => (abs_add_le _ _).trans (add_le_add hp le_rfl)
  refine ⟨ν,hν,hbound,?_ ,?_⟩
  all_goals
    funext t
    unfold PopEval
    rw [integral_map hm.aemeasurable (cont_data (by assumption) t).aestronglyMeasurable]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun p => by simp [φ,add_assoc])
lemma data_prod_shift {k : ℕ} (μ : Measure (Data k)) (ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hM : BoundedData μ) (hN : BoundedReal ν) :
    BoundedData (Measure.map (fun q : Data k × ℝ => (q.1.1,q.1.2+q.2)) (μ.prod ν)) := by
  obtain ⟨M,hM,h1⟩ := hM
  obtain ⟨N,hN,h2⟩ := hN
  let φ : Data k × ℝ → Data k := fun q => (q.1.1,q.1.2+q.2)
  have hφ : Measurable φ := (continuous_fst.fst.prodMk (continuous_fst.snd.add continuous_snd)).measurable
  refine ⟨M+N,by positivity,?_⟩
  change ∀ᵐ p ∂Measure.map φ (μ.prod ν), |p.2|≤M+N
  rw [ae_map_iff hφ.aemeasurable (measurableSet_le continuous_snd.abs.measurable measurable_const)]
  rw [Measure.ae_prod_iff_ae_ae (by exact measurableSet_le ((continuous_fst.snd.add continuous_snd).abs.measurable) measurable_const)]
  filter_upwards [h1] with p hp
  filter_upwards [h2] with s hs
  exact (abs_add_le _ _).trans (add_le_add hp hs)
lemma pop_integrate {k : ℕ} {F G : Fin k → ℝ → ℝ}
    (hF : ∀ i, Continuous (F i)) (hG : ∀ i, Continuous (G i))
    {U V : ℝ → ℝ} (hP : PopPred F G (U,V)) (ν : Measure ℝ)
    [IsFiniteMeasure ν] (hN : BoundedReal ν) :
    PopPred F G (fun t => ∫ s, U (t+s) ∂ν, fun t => ∫ s, V (t+s) ∂ν) := by
  obtain ⟨μ,hμ,hM,rfl,rfl⟩ := hP
  letI : IsFiniteMeasure μ := hμ
  let φ : Data k × ℝ → Data k := fun q => (q.1.1,q.1.2+q.2)
  have hφ : Measurable φ := (continuous_fst.fst.prodMk (continuous_fst.snd.add continuous_snd)).measurable
  let ξ := Measure.map φ (μ.prod ν)
  have hξ : IsFiniteMeasure ξ := inferInstance
  have hB : BoundedData ξ := data_prod_shift μ ν hM hN
  have H (K : Fin k → ℝ → ℝ) (hK : ∀ i, Continuous (K i)) (t : ℝ) :
      (∫ s, PopEval K μ (t+s) ∂ν) = PopEval K ξ t := by
    unfold PopEval
    rw [integral_map hφ.aemeasurable (cont_data hK t).aestronglyMeasurable]
    have hi := (integrable_map_measure (cont_data hK t).aestronglyMeasurable hφ.aemeasurable).mp (data_integrable hK ξ hB t)
    change Integrable (fun q : Data k × ℝ => K q.1.1 (q.1.2+q.2+t)) (μ.prod ν) at hi
    change _ = ∫ q : Data k × ℝ, K q.1.1 (q.1.2+q.2+t) ∂μ.prod ν
    rw [integral_prod_symm _ hi]
    apply integral_congr_ae
    filter_upwards [] with s
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun p => by simp [add_assoc,add_comm t s])
  exact ⟨ξ,hξ,hB,funext (H F hF),funext (H G hG)⟩

/-- Continuous nonnegative weights on a finite interval give a compactly supported finite measure. -/
def weightMeasure (a b : ℝ) (w : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ioc a b)).withDensity (fun s => ENNReal.ofReal (w s))
lemma weight_finite (a b : ℝ) (w : ℝ → ℝ) (hw : Continuous w) : IsFiniteMeasure (weightMeasure a b w) := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a:=a) (b:=b)).bddAbove_image hw.continuousOn
  refine ⟨?_⟩
  unfold weightMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc
    _ ≤ ∫⁻ s, ENNReal.ofReal M ∂(volume.restrict (Ioc a b)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact ENNReal.ofReal_le_ofReal (hM (mem_image_of_mem w ⟨hs.1.le,hs.2⟩))
    _ < ∞ := by rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
lemma weight_bounded (a b : ℝ) (w : ℝ → ℝ) : BoundedReal (weightMeasure a b w) := by
  refine ⟨max |a| |b|,le_trans (abs_nonneg _) (le_max_left _ _),?_⟩
  apply Measure.ae_mono' (withDensity_absolutelyContinuous _ _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [abs_le]
  constructor <;> linarith [hs.1,hs.2,neg_abs_le a,le_abs_self b,le_max_left |a| |b|,le_max_right |a| |b|]
lemma weight_integral (a b : ℝ) (hab : a≤b) (w : ℝ → ℝ) (hw : Continuous w)
    (hn : ∀ s∈Icc a b, 0≤w s) (U : ℝ → ℝ) (t : ℝ) :
    (∫ s, U (t+s) ∂(weightMeasure a b w)) = wbox U a b w t := by
  unfold weightMeasure wbox
  rw [integral_withDensity_eq_integral_toReal_smul (hw.measurable.ennreal_ofReal)
    (Filter.Eventually.of_forall (fun s => ENNReal.ofReal_lt_top)) _, intervalIntegral.integral_of_le hab]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [ENNReal.toReal_ofReal (hn s ⟨hs.1.le,hs.2⟩), smul_eq_mul]
lemma pop_wbox {k : ℕ} {F G : Fin k → ℝ → ℝ}
    (hF : ∀ i, Continuous (F i)) (hG : ∀ i, Continuous (G i))
    {U V : ℝ → ℝ} (hP : PopPred F G (U,V)) {a b : ℝ} (hab : a≤b)
    (w : ℝ → ℝ) (hw : Continuous w) (hn : ∀ s∈Icc a b, 0≤w s) :
    PopPred F G (wbox U a b w,wbox V a b w) := by
  letI : IsFiniteMeasure (weightMeasure a b w) := weight_finite a b w hw
  have h := pop_integrate hF hG hP (weightMeasure a b w) (weight_bounded a b w)
  have eU : (fun t => ∫ s,U (t+s) ∂weightMeasure a b w) = wbox U a b w := funext (weight_integral a b hab w hw hn U)
  have eV : (fun t => ∫ s,V (t+s) ∂weightMeasure a b w) = wbox V a b w := funext (weight_integral a b hab w hw hn V)
  rwa [eU,eV] at h
lemma pop_box {k : ℕ} {F G : Fin k → ℝ → ℝ}
    (hF : ∀ i, Continuous (F i)) (hG : ∀ i, Continuous (G i))
    {U V : ℝ → ℝ} (hP : PopPred F G (U,V)) {a b : ℝ} (hab : a≤b) :
    PopPred F G (box U a b,box V a b) := by
  have h := pop_wbox hF hG hP hab (fun _=>1) continuous_const (fun _ _=>zero_le_one)
  have eU : wbox U a b (fun _=>1)=box U a b := by funext t; simp [wbox,box]
  have eV : wbox V a b (fun _=>1)=box V a b := by funext t; simp [wbox,box]
  rwa [eU,eV] at h
lemma pop_tri {k : ℕ} {F G : Fin k → ℝ → ℝ}
    (hF : ∀ i, Continuous (F i)) (hG : ∀ i, Continuous (G i))
    {U V : ℝ → ℝ} (hP : PopPred F G (U,V)) (hu : Continuous U) (hv : Continuous V)
    {L R : ℝ} (hL : 0<L) (hR : 0<R) :
    PopPred F G (tri U L R,tri V L R) := by
  have hleft := pop_wbox hF hG hP (show -L≤0 by linarith) (fun s=>1+s/L)
    (continuous_const.add (continuous_id.div_const L))
    (fun s hs => by rw [← div_self hL.ne',← add_div]; exact div_nonneg (by linarith [hs.1]) hL.le)
  have hright := pop_wbox hF hG hP hR.le (fun s=>1-s/R)
    (continuous_const.sub (continuous_id.div_const R))
    (fun s hs => by rw [← div_self hR.ne',← sub_div]; exact div_nonneg (by linarith [hs.2]) hR.le)
  have h := pop_cone hF hG _ _ _ _ hleft hright 1 1 zero_lt_one zero_lt_one
  simp only [one_mul] at h
  rw [show tri U L R = _ from funext (tri_eq_wbox hu hL hR), show tri V L R = _ from funext (tri_eq_wbox hv hL hR)]
  exact h

#print axioms pop_integrate
#print axioms pop_tri
end
end DLS
