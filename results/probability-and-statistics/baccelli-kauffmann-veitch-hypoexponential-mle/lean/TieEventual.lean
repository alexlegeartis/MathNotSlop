import HessLocal
import ProjectionApply
open Set Filter Topology MeasureTheory
open scoped BigOperators ENNReal
namespace BKV
noncomputable section
lemma line_strict (d : ℕ→ℝ) (n : ℕ) {g e : ℝ} (hg : 0<g)
    (H : ∀ q : ℝ×ℝ, dist q (g,0)<e → 0≤q.2 →
      q∈localDomain ∧ ∀ v w, avgD2 d n q v w ≤ -(margin g/2)*(v^2+w^2))
    {a b : ℝ×ℝ} (ha : dist a (g,0)<e) (hb : dist b (g,0)<e) (ha0 : 0≤a.2) (hb0 : 0≤b.2)
    (hne : a≠b) :
    StrictConcaveOn ℝ (Icc (0:ℝ) 1) (fun t=>localAvg d n
      (a.1+t*(b.1-a.1),a.2+t*(b.2-a.2))) := by
  let v := b.1-a.1
  let w := b.2-a.2
  let q := fun t : ℝ => (a.1+t*v,a.2+t*w)
  have Hv : 0<v^2+w^2 := by
    by_contra! h
    have h1 : v=0 := by nlinarith [sq_nonneg v,sq_nonneg w]
    have h2 : w=0 := by nlinarith [sq_nonneg v,sq_nonneg w]
    exact hne (Prod.ext (by unfold v at h1; linarith) (by unfold w at h2; linarith))
  have Hd (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : dist (q t) (g,0)<e := by
    have E : q t=(1-t) • a+t • b := by
      apply Prod.ext <;> simp [q,v,w] <;> ring
    rw [E]
    exact (convex_ball (g,0) e) ha hb (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have Hnn (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : 0≤(q t).2 := by
    change 0≤a.2+t*(b.2-a.2)
    nlinarith [mul_nonneg ht.1 hb0,mul_nonneg (sub_nonneg.mpr ht.2) ha0]
  have Hq (t : ℝ) (ht : t∈Icc (0:ℝ) 1) := H (q t) (Hd t ht) (Hnn t ht)
  have D1' (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      HasDerivAt (fun s=>localAvg d n (q s)) (avgD1 d n (q t) v w) t :=
    avg_line_D1 d n a.1 a.2 v w t (sub_pos.mpr (Hq t ht).1.2.2) (Hnn t ht)
  have D2' (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      HasDerivAt (fun s=>avgD1 d n (q s) v w) (avgD2 d n (q t) v w) t :=
    avg_line_D2 d n a.1 a.2 v w t (sub_pos.mpr (Hq t ht).1.2.2) (Hnn t ht)
  apply segment_strict (v:=v) (w:=w) (e:=margin g)
    (fun t ht=>(D1' t ht).continuousAt.continuousWithinAt) (margin_pos hg) Hv
  intro t ht
  have ht' : t∈Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
  have heq : (fun s=>avgD1 d n (q s) v w) =ᶠ[𝓝 t] deriv (fun s=>localAvg d n (q s)) := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    exact (D1' s hs).deriv.symm
  have HH := (D2' t ht').congr_of_eventuallyEq heq.symm
  rw [HH.deriv]
  exact (Hq t ht').2 v w
variable (μ : Measure (Sample 1)) [IsProbabilityMeasure μ]
theorem eventual_ties {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (hμ : UnitExpLaw μ) (hM : ModelFacts μ) {g : ℝ} (hg : 0<g)
    (d : Ω→ℕ→ℝ) (hiid : IIDLaw P (obsLaw μ (trueTie g)) d 1) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ p : Param 1, globalMax μ (d ω) n p →
      ((rates p 1=rates p 0) ↔ mean2 (d ω) n≤3/2*(mean (d ω) n)^2) := by
  have hpos : ∀ᵐ ω ∂P,∀ i,0<d ω i := by
    apply ae_all_iff.2; intro i
    have H := obs_positive μ (trueTie g)
    rw [←hiid.marginal i] at H
    exact (ae_map_iff (hiid.measurable i).aemeasurable (measurableSet_lt measurable_const measurable_id)).mp H
  have hmean := hiid.strong (fun x=>x^1) (by fun_prop) (tie_power_integrable μ hμ hg 1)
  have h4 := hiid.strong (fun x=>x^4) (by fun_prop) (tie_power_integrable μ hμ hg 4)
  have h6 := hiid.strong (fun x=>x^6) (by fun_prop) (tie_power_integrable μ hμ hg 6)
  have hcons := unrestricted_mle μ P hμ hM (trueTie_finite hg) d hiid
  filter_upwards [hpos,hmean,h4,h6,hcons] with ω ho hm h4 h6 hcons
  rw [tie_moment μ hμ hg 1] at hm
  norm_num [Nat.factorial,pow_one] at hm
  rw [tie_moment μ hμ hg 4] at h4
  norm_num [Nat.factorial] at h4
  rw [tie_moment μ hμ hg 6] at h6
  norm_num [Nat.factorial] at h6
  obtain ⟨e,he,hcurv⟩ := local_eventual_curvature hg (d ω) h4 h6
  have Hdiag : Tendsto (fun n=>diag (d ω) n) atTop (𝓝 g) := by
    have Hm : Tendsto (mean (d ω)) atTop (𝓝 (2/g)) := hm
    have H := (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(2:ℝ)) atTop (𝓝 2)).div Hm (by positivity : 2/g≠0)
    have E : 2/(2/g)=g := by field_simp [hg.ne']
    rw [E] at H
    exact H
  have Hb : {p : Param 1 | dist (toLocal p) (g,0)<e}∈𝓝 (trueTie g) := by
    have H := toLocal_cont (trueTie_finite hg)
    have H' : Metric.ball (g,0) e∈𝓝 (toLocal (trueTie g)) := by
      rw [tie_toLocal hg]; exact Metric.ball_mem_nhds _ he
    exact H H' 
  filter_upwards [hcurv,hcons.2 _ Hb,Metric.tendsto_nhds.mp Hdiag e he,eventually_gt_atTop (0:ℕ)] with n Hc Hm Hd hn p hp
  have hq := toLocal_valid hp.1
  have H' : dist (diag (d ω) n, (0:ℝ)) (g,0)<e := by
    simpa [Prod.dist_eq,Real.dist_eq,abs_nonneg] using Hd
  have HS : (toLocal p).2>0 →
      StrictConcaveOn ℝ (Icc (0:ℝ) 1) (fun t=>
        localAvg (d ω) n (diag (d ω) n+t*((toLocal p).1-diag (d ω) n),t*(toLocal p).2)) := by
    intro ht
    simpa using line_strict (d ω) n hg Hc H' (Hm p hp) le_rfl hq.2.1
      (fun heq=> (ne_of_lt ht) (congrArg Prod.snd heq))
  have HT := tie_criterion μ hμ (d ω) hn ho hp HS
  have E := local_gap hp.1
  constructor
  · intro h
    rw [h,sub_self] at E
    apply HT.mp
    have hh : Real.sqrt (toLocal p).2=0 := by linarith
    exact (Real.sqrt_eq_zero hq.2.1).mp hh
  · intro h
    have hh := HT.mpr h
    rw [hh,Real.sqrt_zero,mul_zero] at E
    exact sub_eq_zero.mp E
end
end BKV
