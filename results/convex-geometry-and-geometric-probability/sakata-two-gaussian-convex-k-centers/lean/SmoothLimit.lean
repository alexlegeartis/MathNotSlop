import Mathlib.Tactic.Abel
import SmoothRegular
import Potential
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
namespace Sakata
open Set Filter MeasureTheory Real Topology
noncomputable section

def m (k:ℕ) : ℝ := (k:ℝ)+1
lemma m_pos (k:ℕ) : 0<m k := by unfold m; positivity
lemma m_lim : Tendsto m atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
lemma m_inv_lim : Tendsto (fun k=>(m k)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp m_lim

lemma ell_interior_neg {n:ℕ} {w e:ℝ} (hw:0<w) (he:0<e) {x:X n}
    (hx:x∈interior (wedge n w e)) (i:Facet n) : ell w e i x<0 := by
  have hle:ell w e i x≤0 := (wedge_iff_ell w e x).mp (interior_subset hx) i
  by_contra hnot
  have h0:ell w e i x=0 := le_antisymm hle (le_of_not_gt hnot)
  obtain ⟨r,hr,hball⟩:=Metric.isOpen_iff.mp isOpen_interior x hx
  let t:=r/(2*(‖x-center n‖+1))
  have ht:0<t := by unfold t; positivity
  have hdist : dist (x+t•(x-center n)) x<r := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    unfold t
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity : 0<2*(‖x-center n‖+1))]
    nlinarith [mul_nonneg hr.le (norm_nonneg (x-center n))]
  have hy : x+t•(x-center n)∈wedge n w e := interior_subset (hball hdist)
  have hyell := (wedge_iff_ell w e _).mp hy i
  have hdir := ell_line w e i (center n) (x-center n) 1
  rw [one_smul,show center n+(x-center n)=x by abel,one_mul] at hdir
  rw [ell_line,h0] at hyell
  have hcn:=ell_center_neg hw he i
  nlinarith [mul_pos ht (show 0<ell w e i (x-center n)-ell w e i 0 by linarith)]

lemma smoothFn_lim {n:ℕ} {w e:ℝ} {x:X n} (hx:∀ i:Facet n,ell w e i x<0) :
  Tendsto (fun k=>smoothFn w e (m k) x) atTop (𝓝 0) := by
  have hsum : Tendsto (fun k=>∑ i:Facet n,exp (m k*ell w e i x)) atTop (𝓝 (∑ _i:Facet n,(0:ℝ))) := by
    apply tendsto_finsetSum
    intro i hi
    have H:=m_lim.atTop_mul_const_of_neg (hx i)
    exact tendsto_exp_atBot.comp H
  have hsq : Tendsto (fun k=>sq (x-center n)/m k) atTop (𝓝 (sq (x-center n)*0)) := by
    simpa [div_eq_mul_inv] using m_inv_lim.const_mul (sq (x-center n))
  simpa [smoothFn] using hsum.add hsq
lemma smooth_center_eventually {n:ℕ} {w e:ℝ} (hw:0<w) (he:0<e) :
  ∀ᶠ k in atTop,smoothFn w e (m k) (center n)<1 :=
  (smoothFn_lim (ell_center_neg hw he)).eventually (gt_mem_nhds zero_lt_one)
lemma smooth_body {n:ℕ} {w e m:ℝ} (hw:0<w) (he:0<e) (hm:0<m) (hc:smoothFn w e m (center n)<1) : Body (smoothBody n w e m) := by
  refine ⟨smooth_compact n hw he hm,smooth_convex n w e hm,?_⟩
  let U : Set (X n) := {x|smoothFn w e m x<1}
  have hU : IsOpen U := isOpen_lt (smoothFn_cont w e m) continuous_const
  have hsub : U⊆smoothBody n w e m := fun x hx=>(show smoothFn w e m x < 1 from hx).le
  exact ⟨center n,interior_maximal hsub hU hc⟩

def missing (n:ℕ) (w e:ℝ) (k:ℕ) : ℝ := ∫ u in wedge n w e,(smoothBody n w e (m k))ᶜ.indicator (fun _=> (1:ℝ)) u
lemma missing_lim (n:ℕ) {w e:ℝ} (hw:0<w) (he:0<e) : Tendsto (missing n w e) atTop (𝓝 0) := by
  let K:=wedge n w e
  have hK:=wedge_compact n hw.le he.le
  haveI : IsFiniteMeasure ((volume:Measure (X n)).restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  letI : Measure.IsAddHaarMeasure (volume : Measure (Fin n → ℝ)) := MeasureTheory.isAddHaarMeasure_volume_pi (Fin n)
  letI : Measure.IsAddHaarMeasure (volume : Measure (ℝ × (Fin n → ℝ))) := by
    exact Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure (Fin n → ℝ))
  letI : Measure.IsAddHaarMeasure (volume : Measure (ℝ × (ℝ × (Fin n → ℝ)))) := by
    exact Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure (ℝ × (Fin n → ℝ)))
  letI : Measure.IsAddHaarMeasure (volume : Measure (X n)) := by
    exact Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure (ℝ × (ℝ × (Fin n → ℝ))))
  have hfront:(volume:Measure (X n)) (frontier K)=0 := (wedge_convex n w e).addHaar_frontier volume
  have ha : ∀ᵐ u ∂volume,u∉frontier K := by simpa [ae_iff] using hfront
  have hi : ∀ᵐ u ∂(volume:Measure (X n)).restrict K,u∈interior K := by
    filter_upwards [ae_restrict_mem (μ:=volume) hK.measurableSet,ae_restrict_of_ae ha] with u hu hn
    by_contra H; exact hn ⟨subset_closure hu,H⟩
  unfold missing
  have hzero : (0:ℝ) = ∫ _u in K, (0:ℝ) := by simp
  rw [hzero]
  apply tendsto_integral_filter_of_dominated_convergence
    (μ := (volume : Measure (X n)).restrict K)
    (F := fun k => (smoothBody n w e (m k))ᶜ.indicator (fun _ => (1:ℝ)))
    (f := fun _ => (0:ℝ)) (fun _:X n=>(1:ℝ))
  · exact Eventually.of_forall fun k=> (measurable_const.indicator (smooth_closed n w e (m k)).measurableSet.compl).aestronglyMeasurable
  · exact Eventually.of_forall fun k=>ae_of_all _ fun u=>by by_cases h:u∈smoothBody n w e (m k) <;> simp [Set.indicator, h]
  · exact integrable_const _
  · filter_upwards [hi] with u hu
    have H:=smoothFn_lim (fun i=>ell_interior_neg hw he hu i)
    apply tendsto_const_nhds.congr'
    filter_upwards [H.eventually (gt_mem_nhds zero_lt_one)] with k hk
    exact (indicator_of_notMem (show u∉(smoothBody n w e (m k))ᶜ from not_not.mpr hk.le) _).symm

lemma perturb_bound {n:ℕ} {w e:ℝ} (hw:0<w) (he:0<e) (k:ℕ) (ρ:ℝ) (x:X n) :
    0≤potential (wedge n w e) ρ x-potential (smoothBody n w e (m k)) ρ x ∧
    potential (wedge n w e) ρ x-potential (smoothBody n w e (m k)) ρ x≤missing n w e k := by
  let K:=wedge n w e
  let J:=smoothBody n w e (m k)
  have hK:=wedge_compact n hw.le he.le
  have hJ:=smooth_compact n hw he (m_pos k)
  have hsub:J⊆K:=smooth_sub (m_pos k)
  have h0:potential J ρ x≤potential K ρ x :=
    setIntegral_mono_set (pot_integrable hK ρ x) (ae_of_all _ fun u=>(g_pos _ _ _).le) (Eventually.of_forall hsub)
  refine ⟨sub_nonneg.mpr h0,?_⟩
  have hJK : (∫ u in K,J.indicator (g ρ x) u)=potential J ρ x := by
    rw [integral_indicator hJ.measurableSet,Measure.restrict_restrict hJ.measurableSet,inter_eq_left.mpr hsub]
    rfl
  have hbase : Integrable (g ρ x) ((volume : Measure (X n)).restrict K) := pot_integrable hK ρ x
  have hI : Integrable (J.indicator (g ρ x)) ((volume : Measure (X n)).restrict K) := hbase.indicator hJ.measurableSet
  haveI : IsFiniteMeasure ((volume:Measure (X n)).restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have hM : Integrable (Jᶜ.indicator (fun _=> (1:ℝ))) ((volume : Measure (X n)).restrict K) := (integrable_const (μ := (volume : Measure (X n)).restrict K) (1:ℝ)).indicator hJ.measurableSet.compl
  have H := integral_mono (hbase.sub hI) hM (fun u=>by
    simp only [Pi.sub_apply]
    by_cases h:u∈J
    · simp [indicator_of_mem h,h]
    · simp only [indicator_of_notMem h,indicator_of_mem (show u∈Jᶜ from h),sub_zero]
      exact g_le _ _ _)
  simp only [Pi.sub_apply] at H
  rw [integral_sub hbase hI,hJK] at H
  exact H
end
end Sakata
