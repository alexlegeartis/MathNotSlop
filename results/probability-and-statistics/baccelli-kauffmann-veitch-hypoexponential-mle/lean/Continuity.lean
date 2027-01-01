import Bounds
open Set Filter Topology MeasureTheory
namespace BKV
noncomputable section
variable {k : ℕ} (μ : Measure (Sample k)) [IsProbabilityMeasure μ]
def jointGood (k : ℕ) : Set (Param k × ℝ) := {q | Good q.1 ∧ 0<q.2}
lemma density_continuous_joint (hμ : UnitExpLaw μ) :
    ContinuousOn (fun q : Param k×ℝ => density μ q.1 q.2) (jointGood k) := by
  intro p hp
  have ha : Continuous (fun q : Param k×ℝ => q.1.1) := by fun_prop
  have hx : Continuous (fun q : Param k×ℝ => q.2) := continuous_snd
  have hax : Continuous (fun q : Param k×ℝ => q.1.1*q.2) := ha.mul hx
  let F : (Param k×ℝ)→Sample k→ℝ := fun q z => cut q.1.1 q.2 (waiting q.1.2 z)
  have HI : Tendsto (fun q => ∫ z,F q z ∂μ) (𝓝[jointGood k] p) (𝓝 (∫ z,F p z ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => Real.exp (p.1.1*p.2+1)) ?_ ?_ (integrable_const _) ?_
    · exact Eventually.of_forall (fun q => ((cut_meas _ _).comp (waiting_cont _).measurable).aestronglyMeasurable)
    · have H := hax.continuousWithinAt (s:=jointGood k) (x:=p)
      filter_upwards [self_mem_nhdsWithin, H.tendsto.eventually_lt_const (show p.1.1*p.2 < p.1.1*p.2+1 by linarith)] with q hq hq'
      apply Eventually.of_forall
      intro z
      rw [Real.norm_eq_abs]
      exact (cut_abs_le (y:=waiting q.1.2 z) (x:=q.2) hq.1.1.le).trans (Real.exp_le_exp.mpr hq'.le)
    · filter_upwards [hμ.noAtom p.1.2 p.2 (fun i => (hp.1.2.2 i).1) hp.2] with z hz
      have hw : Continuous (fun q : Param k×ℝ => waiting q.1.2 z) := by unfold waiting; fun_prop
      have hd : Tendsto (fun q : Param k×ℝ => waiting q.1.2 z-q.2) (𝓝[jointGood k] p) (𝓝 (waiting p.1.2 z-p.2)) :=
        (hw.sub hx).continuousWithinAt.tendsto
      rcases lt_or_gt_of_ne hz with h|h
      · have hn : ∀ᶠ q in 𝓝[jointGood k] p, waiting q.1.2 z-q.2<0 := hd.eventually_lt_const (sub_neg.mpr h)
        have HE : Continuous (fun q : Param k×ℝ => Real.exp (q.1.1*waiting q.1.2 z)) := Real.continuous_exp.comp (ha.mul hw)
        unfold F cut
        rw [if_pos h.le]
        apply HE.continuousWithinAt.tendsto.congr'
        filter_upwards [hn] with q hq
        rw [if_pos (sub_neg.mp hq).le]
      · have hn : ∀ᶠ q in 𝓝[jointGood k] p, 0<waiting q.1.2 z-q.2 := hd.eventually_const_lt (sub_pos.mpr h)
        unfold F cut
        rw [if_neg (not_le.mpr h)]
        apply tendsto_const_nhds.congr'
        filter_upwards [hn] with q hq
        rw [if_neg (not_le.mpr (sub_pos.mp hq))]
  have Hprior : Continuous (fun q : Param k×ℝ => q.1.1*Real.exp (-q.1.1*q.2)) := by fun_prop
  have H := Hprior.continuousWithinAt.tendsto.mul HI
  change Tendsto _ _ (𝓝 (density μ p.1 p.2))
  rw [density,if_pos hp.2]
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with q hq
  rw [density,if_pos hq.2]
lemma density_continuous_param (hμ : UnitExpLaw μ) {x : ℝ} (hx : 0<x) :
    ContinuousOn (fun p : Param k => density μ p x) {p | Good p} :=
  (density_continuous_joint μ hμ).comp (show ContinuousOn (fun p : Param k => (p,x)) _ by fun_prop)
    (fun p hp => ⟨hp,hx⟩)
lemma density_continuous_x (hμ : UnitExpLaw μ) {p : Param k} (hp : Good p) :
    ContinuousOn (density μ p) (Ioi 0) :=
  (density_continuous_joint μ hμ).comp (show ContinuousOn (fun x : ℝ => (p,x)) _ by fun_prop)
    (fun x hx => ⟨hp,hx⟩)
lemma density_measurable (hμ : UnitExpLaw μ) {p : Param k} (hp : Good p) :
    Measurable (density μ p) := by
  have H := (density_continuous_x μ hμ hp).measurable_piecewise
    (continuousOn_const : ContinuousOn (fun _ : ℝ => (0:ℝ)) (Ioi 0)ᶜ) measurableSet_Ioi
  convert H using 1
  funext x
  by_cases hx : 0<x <;> simp [density,Set.piecewise,hx]
def logDensity (p : Param k) (x : ℝ) : ℝ := Real.log (density μ p x)
lemma logDensity_measurable (hμ : UnitExpLaw μ) {p : Param k} (hp : Good p) :
    Measurable (logDensity μ p) := Real.measurable_log.comp (density_measurable μ hμ hp)
lemma logDensity_continuous (hμ : UnitExpLaw μ) {x : ℝ} (hx : 0<x) :
    ContinuousOn (fun p : Param k => logDensity μ p x) {p | Good p} :=
  (density_continuous_param μ hμ hx).log (fun p hp => (density_pos μ hμ hp hx).ne')
end
end BKV
