module

public import TwistLoops
public import OnTwist
public import TangentFrame
public import Clock
public import DifferentialGeometry.Geometry.Comparison.DistanceHessianLocal

@[expose] public section

noncomputable section
open Real Set Module Manifold DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff RealInnerProductSpace
namespace Katz.Twist
variable {m d : ℕ} (G : Model m d)

open intervalIntegral MeasureTheory Bundle
lemma continuous_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (q : SmoothRiemannianMetric I M) {f : ℝ → M} (hf : Continuous f)
    {v : ∀ s, TangentSpace I (f s)}
    (hv : Continuous (fun t ↦ (⟨f t,v t⟩ : TangentBundle I M))) :
    Continuous (fun t ↦ q.inner (f t) (v t) (v t)) := by
  have he : Continuous (fun t ↦ (⟨f t, q.inner (f t) (v t) (v t)⟩ :
      TotalSpace ℝ (Bundle.Trivial M ℝ))) :=
    (q.contMDiff.continuous.comp hf).clm_bundle_apply₂ (F₁ := E) (F₂ := E) hv hv
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  have ht := he.continuousAt (x := t)
  rw [FiberBundle.continuousAt_totalSpace] at ht
  exact ht.2

variable [NeZero m] [NeZero d]

/-- The infimum of Riemannian lengths of non-nullhomotopic C¹ loops.
`metricPathELength` uses Mathlib's `Manifold.pathELength` with the metric q. -/
def systole (q : MetricOn G) : ℝ :=
  ⨅ c : Essential G, (metricPathELength q c.val.path 0 1).toReal

variable {G}
namespace Up

abbrev vel (p : Up G) (s : ℝ) : TV (p.path s) :=
  mfderiv 𝓘(ℝ) (model m d) p.path s 1

def sq (p : Up G) (q : MetricOn G) (s : ℝ) :=
  (upMetric G q).inner (p.path s) (p.vel s) (p.vel s)

def energy (p : Up G) (q : MetricOn G) := ∫ s in (0 : ℝ)..1, p.sq q s

def length (p : Up G) (q : MetricOn G) := ∫ s in (0 : ℝ)..1, √(p.sq q s)

omit [NeZero d] in
lemma sq_nonneg' (p : Up G) (q : MetricOn G) (s : ℝ) : 0 ≤ p.sq q s :=
  metric_inner_self_nonneg _ _ _

omit [NeZero d] in

lemma sq_cont (p : Up G) (q : MetricOn G) : Continuous (p.sq q) := by
  let g := upMetric G q
  have hc : Continuous (fun t : ℝ ↦ (⟨t,(1 : ℝ)⟩ : TangentBundle 𝓘(ℝ) ℝ)) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  have hv : Continuous (fun t ↦ (⟨p.path t, p.vel t⟩ : TangentBundle (model m d) (Cover m d))) :=
    (p.smooth.continuous_tangentMap (by simp)).comp hc
  exact continuous_eval g p.smooth.continuous hv

omit [NeZero d] in
lemma length_nonneg (p : Up G) (q : MetricOn G) : 0 ≤ p.length q :=
  integral_nonneg zero_le_one fun _ _ ↦ sqrt_nonneg _

theorem project_length (p : Up G) (q : MetricOn G) :
    (metricPathELength q p.project.val.path 0 1).toReal = p.length q := by
  have h : p.project.val.path = proj G ∘ p.path := rfl
  rw [h, metricPathELength_eq, length,integral_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc]
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun s ↦ sqrt_nonneg _)
    ((p.sq_cont q).sqrt.aestronglyMeasurable)]
  congr 1
  apply lintegral_congr
  intro t
  rw [mfderiv_comp_apply t ((proj_local G).mdifferentiable (by simp) _)
    (p.smooth.mdifferentiable (by simp) t),sq,upMetric,localPullMetric_inner]
  rfl

omit [NeZero d] in
lemma change_time (r : Clock) : ContDiff ℝ 1 r.f := by
  rw [contDiff_one_iff_deriv]
  exact ⟨fun s ↦ (r.diff s).differentiableAt, (show deriv r.f = r.d from
    funext fun s ↦ (r.diff s).deriv).symm ▸ r.dc⟩

def change (p : Up G) (r : Clock) : Up G where
  path := p.path ∘ r.f
  smooth := p.smooth.comp (change_time r).contMDiff
  k := p.k
  nz := p.nz
  closes := by simp only [Function.comp_apply,r.one,r.zero,p.closes]

omit [NeZero d] in
theorem vel_change (p : Up G) (r : Clock) (s : ℝ) :
    (p.change r).vel s = r.d s • p.vel (r.f s) := by
  have he : mfderiv 𝓘(ℝ) 𝓘(ℝ) r.f s 1 = r.d s := by
    rw [mfderiv_eq_fderiv]
    exact (r.diff s).deriv
  change mfderiv 𝓘(ℝ) (model m d) (p.path ∘ r.f) s 1 = _
  rw [mfderiv_comp_apply s (p.smooth.mdifferentiable (by simp) _)
    ((change_time r).contMDiff.mdifferentiable (by simp) s)]
  erw [he]
  refine Eq.trans ?_ (map_smul (mfderiv 𝓘(ℝ) (model m d) p.path (r.f s)) (r.d s) 1)
  congr 1
  exact (mul_one (r.d s)).symm

omit [NeZero d] in
theorem sq_change (p : Up G) (q : MetricOn G) (r : Clock) (s : ℝ) :
    (p.change r).sq q s = r.d s ^ 2 * p.sq q (r.f s) := by
  unfold sq
  erw [vel_change,map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul]
  rw [← mul_assoc,← _root_.sq]; rfl

omit [NeZero d] in
theorem reparametrize (p : Up G) (q : MetricOn G) {ε : ℝ} (he : 0 < ε) :
    ∃ r : Clock, (p.change r).energy q ≤ (p.length q + ε)^2 := by
  obtain ⟨r,hr⟩ := regular_clock (p.sq_cont q).sqrt (fun _ ↦ sqrt_nonneg _) he
  refine ⟨r,?_⟩
  have hb (s : ℝ) : (p.change r).sq q s ≤ (p.length q + ε)^2 := by
    let u := √(p.sq q (r.f s))
    have hu : 0 ≤ u := sqrt_nonneg _
    have hl := p.length_nonneg q
    have hu' : u^2 = p.sq q (r.f s) := sq_sqrt (p.sq_nonneg' q _)
    rw [sq_change,← hu',← mul_pow,hr]
    change ((p.length q + ε)/(u + ε) * u)^2 ≤ _
    apply pow_le_pow_left₀ (by positivity)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right he.le) (by positivity)
  simpa only [energy, intervalIntegral.integral_const, sub_zero, one_smul] using integral_mono_on
    (μ := volume) zero_le_one (((p.change r).sq_cont q).intervalIntegrable _ _)
      intervalIntegrable_const (fun s _ ↦ hb s)

end Up

theorem lower_sys (q : MetricOn G) {c : ℝ} (h : ∀ p : Up G, c ≤ p.energy q) :
    c ≤ systole G q ^ 2 := by
  suffices √c ≤ systole G q from (show c ≤ √c ^ 2 by rw [Real.sq_sqrt']; exact le_max_left _ _).trans
    (pow_le_pow_left₀ (sqrt_nonneg _) this 2)
  apply le_ciInf
  intro l
  obtain ⟨p,hp⟩ := all_lift l
  rw [← hp,p.project_length]
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨r,hr⟩ := p.reparametrize q he
  have hv := sqrt_le_sqrt ((h _).trans hr)
  have hl := p.length_nonneg q
  rwa [sqrt_sq (by positivity)] at hv

theorem upper_sys (q : MetricOn G) (p : Up G) {c : ℝ} (h : ∀ s, p.sq q s ≤ c) :
    systole G q ^ 2 ≤ c := by
  have hb : ∀ l : Essential G, 0 ≤ (metricPathELength q l.val.path 0 1).toReal :=
    fun _ ↦ ENNReal.toReal_nonneg
  have hp : systole G q ≤ p.length q := by
    rw [← p.project_length]
    exact ciInf_le ⟨0, by rintro _ ⟨l,rfl⟩; exact hb l⟩ p.project
  have ht : p.length q ≤ √c := by
    simpa only [Up.length, intervalIntegral.integral_const, sub_zero, one_smul] using integral_mono_on
      (μ := volume) zero_le_one ((p.sq_cont q).sqrt.intervalIntegrable _ _) intervalIntegrable_const
        (fun s _ ↦ sqrt_le_sqrt (h s))
  exact (pow_le_pow_left₀ (le_ciInf hb) (hp.trans ht) 2).trans_eq
    (sq_sqrt ((p.sq_nonneg' q 0).trans (h 0)))

end Katz.Twist
