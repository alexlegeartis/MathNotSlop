import BoundaryInput
import TieCriterion
import GapScale
open Set Filter Topology MeasureTheory
open scoped BigOperators ENNReal
namespace BKV
noncomputable section
lemma localLog_meas (q : ℝ×ℝ) : Measurable (localLog q.1 q.2) := by
  unfold localLog
  have H : Continuous (A 0) := A_cont 0
  fun_prop
lemma tie_toLocal {g : ℝ} (hg : 0<g) : toLocal (trueTie g)=(g,0) := by
  simp [toLocal,trueTie] <;> field_simp [hg.ne'] <;> ring
lemma toLocal_meas : Measurable toLocal := by unfold toLocal; fun_prop
lemma av_efficient {Ω : Type*} (d : Ω→ℕ→ℝ) (g : ℝ) (n : ℕ) (ω : Ω) :
    av d (efficient g) n ω=av d (scoreH g) n ω+av d (scoreR g) n ω/g := by
  unfold av efficient
  simp only [Finset.sum_add_distrib,←Finset.sum_div]
  ring
lemma quadratic_pos {g : ℝ} (hg : 0<g) (v w : ℝ) (h : 0<v^2+w^2) :
    0<2/g^2*v^2+2*(-2/g^3)*v*w+7/(3*g^4)*w^2 := by
  have H := curvature hg v w
  have H' := mul_pos (margin_pos hg) h
  have E : 2/g^2*v^2+2*(-2/g^3)*v*w+7/(3*g^4)*w^2 =
      -((-2/g^2)*v^2+4/g^3*v*w-7/(3*g^4)*w^2) := by ring
  rw [E]
  apply H'.trans_le
  have K := neg_le_neg H
  simpa only [neg_mul,neg_neg] using K
variable (μ : Measure (Sample 1)) [IsProbabilityMeasure μ]
theorem projection_error {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (hμ : UnitExpLaw μ) (hM : ModelFacts μ) {g : ℝ} (hg : 0<g)
    (d : Ω→ℕ→ℝ) (hiid : IIDLaw P (obsLaw μ (trueTie g)) d 1)
    (hind : IndependentSample P (obsLaw μ (trueTie g)) d)
    (p : ℕ→Ω→Param 1) (hpmeas : ∀ n,Measurable (p n))
    (hmax : ∀ᵐ ω ∂P, ∀ᶠ n in atTop,globalMax μ (d ω) n (p n ω))
    (SL : BoundaryProjectionInput) :
    smallError P (fun n ω=>Real.sqrt n*(toLocal (p n ω)).2 -
      max 0 (3*g^4*av d (efficient g) n ω)) := by
  obtain ⟨ε,K,hε,hK,hBounds⟩ := local_bounds hg
  have hpos : ∀ᵐ ω ∂P,∀ i,0<d ω i := by
    apply ae_all_iff.2; intro i
    have H := obs_positive μ (trueTie g)
    rw [←hiid.marginal i] at H
    exact (ae_map_iff (hiid.measurable i).aemeasurable (measurableSet_lt measurable_const measurable_id)).mp H
  have hconsistent := unrestricted_mle μ P hμ hM (trueTie_finite hg) d hiid
  have hLoc : ∀ᵐ ω ∂P, Tendsto (fun n=>toLocal (p n ω)) atTop (𝓝 (g,0)) ∧
      ∀ᶠ n in atTop, toLocal (p n ω)∈halfPlane ∧
        ∀ q∈Metric.ball (g,0) ε ∩ halfPlane,
          ∑ i∈Finset.range n,localLog q.1 q.2 (d ω i) ≤
          ∑ i∈Finset.range n,localLog (toLocal (p n ω)).1 (toLocal (p n ω)).2 (d ω i) := by
    filter_upwards [hmax,hconsistent,hpos] with ω hm hc hd
    have H : Tendsto (fun n=>p n ω) atTop (𝓝 (trueTie g)) := by
      apply tendsto_def.2
      intro U hU
      filter_upwards [hc.2 U hU,hm] with n H hn
      exact H _ hn
    have hL := (toLocal_cont (trueTie_finite hg)).tendsto.comp H
    rw [tie_toLocal hg] at hL
    refine ⟨hL,?_⟩
    filter_upwards [hm,eventually_gt_atTop (0:ℕ)] with n hn hnpos
    have hq := toLocal_valid hn.1
    refine ⟨hq.2.1,fun q hq' =>?_⟩
    obtain ⟨hQ,hr,_⟩ := hBounds q hq'.1 hq'.2
    have hqd : q∈localDomain := ⟨hr,hq'.2,sub_pos.mp hQ⟩
    have HH : localAvg (d ω) n q≤localAvg (d ω) n (toLocal (p n ω)) :=
      (global_to_local μ hμ (d ω) hd hn) hqd
    exact (div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hnpos)).mp HH
  have hMom : Integrable (fun x : ℝ=>1+x^6) (obsLaw μ (trueTie g)) := by
    letI : IsProbabilityMeasure (obsLaw μ (trueTie g)) := hM.prob _ (trueTie_finite hg).1
    exact (integrable_const 1).add (tie_power_integrable μ hμ hg 6)
  have H := SL P (obsLaw μ (trueTie g)) d g
    (fun q x=>localLog q.1 q.2 x)
    (fun q x v w=>D1 q.1 q.2 x v w)
    (fun q x v w=>D2 q.1 q.2 x v w)
    (fun q x v w=>D3 q.1 q.2 x v w)
    (scoreR g) (scoreH g) (2/g^2) (-2/g^3) (7/(3*g^4))
    (fun n ω=>toLocal (p n ω))
    (fun X Y=>(vStar g X Y,wStar g X Y)) ε K hind hiid.measurable
    (fun n=>toLocal_meas.comp (hpmeas n)) hε hK
    (fun q _ => localLog_meas q) ?_ ?_ hMom (score_at_truth hg) ?_ ?_
    (quadratic_pos hg) hLoc ?_
  · simpa only [wStar,av_efficient] using H
  · intro q hq x v w
    obtain ⟨hQ,hr,_⟩ := hBounds q hq.1 hq.2
    have hh : 0≤q.2 := hq.2
    refine ⟨?_,?_,?_⟩
    · simpa using local_D1 q.1 q.2 x v w 0 (by simpa using hQ) (by simpa using hh)
    · simpa using local_D2 q.1 q.2 x v w 0 (by simpa using hQ) (by simpa using hh)
    · simpa using local_D3 q.1 q.2 x v w 0 (by simpa using hQ) (by simpa using hh)
  · intro q hq
    exact (hBounds q hq.1 hq.2).2.2
  · intro v w
    convert score_moments μ hμ hg hM v w using 1 <;> ring
  · intro v w
    convert hessian_moment μ hμ hg hM v w using 1 <;> ring
  · intro X Y
    refine ⟨(show 0≤wStar g X Y from le_max_left _ _),fun q hq=>?_⟩
    have H := projection_gap hg X Y q.1 q.2 hq
    have H0 : 0≤(q.1-q.2/g-g^2*X/2)^2/g^2+(q.2-wStar g X Y)^2/(6*g^4) := by positivity
    have HH := H0.trans H
    have E (v w : ℝ) : qObj (2/g^2) (-2/g^3) (7/(3*g^4)) X Y v w =
        obj g X Y v w := by unfold qObj obj; ring
    rw [E,E]
    exact sub_nonneg.mp HH
end
end BKV
