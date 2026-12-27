module

public import LiftCoordinates
public import RicciEstimate
public import Slope

@[expose] public section

noncomputable section
open Real Set Module Manifold DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff RealInnerProductSpace Topology
namespace Katz.Twist
variable {m d : ℕ} (G : Model m d)

open intervalIntegral Filter DifferentialGeometry.Geometry.Curvature
variable [NeZero m] [NeZero d]

omit [NeZero d] in
theorem Up.support {G : Model m d} (p : Up G) {q : MetricOn G} {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (h : ∀ s, a * p.coords.h s + b * p.coords.vert s ≤ p.sq q s) :
    b - (1-a)^2 ≤ p.energy q := by
  have hh := p.coords.hc.intervalIntegrable (μ := MeasureTheory.volume) 0 1
  have hv := p.coords.vertc.intervalIntegrable (μ := MeasureTheory.volume) 0 1
  have hl := integral_mono_on zero_le_one ((hh.const_mul a).add (hv.const_mul b))
    ((p.sq_cont q).intervalIntegrable _ _) (fun s _ ↦ h s)
  rw [integral_add (hh.const_mul a) (hv.const_mul b),integral_const_mul,integral_const_mul] at hl
  exact (p.coords.support ha hb).trans hl

theorem initial_systole : systole G (initial G) = 1 := by
  have h : upMetric G (initial G) = coverMetric G := initial_pull G
  have lo : 1 ≤ systole G (initial G)^2 := by
    refine lower_sys _ fun p ↦ ?_
    have hb : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
    have ht := p.support (q := initial G) hb hb (fun s ↦ by
      rw [Up.sq,h,p.norm_coords,one_mul,one_mul])
    simpa using ht
  have hi : systole G (initial G)^2 ≤ 1 := by
    refine upper_sys _ (meridian G) (fun s ↦ ?_)
    rw [Up.sq,h,meridian_vel]
    change (coverMetric G).inner (north G,s) (ver (north G,s)) (ver (north G,s)) ≤ _
    rw [vv]; simp [warp_north]
  have hn : 0 ≤ systole G (initial G) := le_ciInf fun _ ↦ ENNReal.toReal_nonneg
  nlinarith

variable {T : ℝ} {g : ℝ → MetricOn G}

/-- Uniform estimate for *any* solution with the prescribed initial metric. -/
theorem systole_estimate (h : Flow.Solution (initial G) g T) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in 𝓝[≥] (0 : ℝ),
      |systole G (g t)^2 - (1 - 4*t*∑ j, G.θ j ^ 2)| ≤ B*t^2 := by
  obtain ⟨C,hC,hb⟩ := up_taylor G h
  obtain ⟨K,hK,hr⟩ := ricci_bound G h
  refine ⟨C + (2*K+C)^2,by positivity,?_⟩
  have hi : Tendsto (fun t : ℝ ↦ t) (𝓝[≥] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hsmall (x : ℝ) : ∀ᶠ t in 𝓝[≥] (0 : ℝ), t*(2*x + C*t) < 1 :=
    (hi.mul ((hi.const_mul C).const_add (2*x))).eventually_lt_const (by simp)
  filter_upwards [self_mem_nhdsWithin,hi.eventually_lt_const (half_pos h.positive),
    hi.eventually_lt_const zero_lt_one,hsmall K,hsmall G.trace] with t ht hu h1 ha htr
  have ht' : 0 ≤ t := ht
  have hI : t ∈ Icc 0 (T/2) := ⟨ht',hu.le⟩
  have hT := G.trace_nonneg
  have h₁ : 1 - t*(2*K+C*t) ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr ha.le, sub_le_self _ (by positivity)⟩
  have h₂ : 1 - t*(2*G.trace+C*t) ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr htr.le, sub_le_self _ (by positivity)⟩
  have low : 1 - t*(2*G.trace+C*t) - (1-(1-t*(2*K+C*t)))^2 ≤ systole G (g t)^2 := by
    refine lower_sys _ fun p ↦ p.support h₁ h₂ (fun s ↦ ?_)
    have hl := (abs_le.mp (hb t hI (p.path s) (p.vel s))).1
    rw [p.norm_coords] at hl
    have hr' := hr (p.path s) (p.vel s)
    erw [← p.hor_coords, ← p.vert_coords] at hr'
    unfold Up.sq
    linear_combination hl + 2*t*hr'
  have high : systole G (g t)^2 ≤ 1 - 2*t*G.trace + C*t^2 := by
    refine upper_sys _ (meridian G) fun s ↦ ?_
    have h' := (abs_le.mp (hb t hI (north G,s) (ver (north G,s)))).2
    rw [vv,vertical_north] at h'
    simp only [warp_north,one_pow,mul_one] at h'
    rw [Up.sq,meridian_vel]
    exact sub_le_iff_le_add'.mp h'
  have hw := pow_le_pow_left₀ (show 0 ≤ 2*K+C*t by positivity)
    (add_le_add_right (mul_le_of_le_one_right hC h1.le) (2*K)) 2
  rw [Model.trace] at low high
  rw [abs_le]
  constructor
  · linarith only [low, mul_le_mul_of_nonneg_right hw (sq_nonneg t)]
  · linarith only [high, mul_nonneg (sq_nonneg (2*K + C)) (sq_nonneg t)]

theorem systole_derivative (h : Flow.Solution (initial G) g T) :
    HasDerivWithinAt (fun t ↦ systole G (g t)^2) (-4 * ∑ j, G.θ j^2) (Ioi 0) 0 := by
  obtain ⟨B,_,he⟩ := systole_estimate G h
  let a := -4 * ∑ j, G.θ j^2
  have hi : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hs : ∀ᶠ t in 𝓝[>] (0 : ℝ), a - B*t ≤ slope (fun t ↦ systole G (g t)^2) 0 t ∧
      slope (fun t ↦ systole G (g t)^2) 0 t ≤ a + B*t := by
    filter_upwards [self_mem_nhdsWithin,he.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)]
      with t ht he
    have hp : 0 < t := ht
    rw [slope_def_field,h.start,initial_systole,sub_zero,le_div_iff₀ hp,div_le_iff₀ hp]
    unfold a
    constructor <;> linarith [abs_le.mp he]
  rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ ?_ (hs.mono fun _ h ↦ h.1)
    (hs.mono fun _ h ↦ h.2)
  · simpa [a] using (hi.const_mul B).const_sub a
  · simpa [a] using (hi.const_mul B).const_add a

theorem realization :
    systole G (initial G) = 1 ∧
    ∃ (T : ℝ) (g : ℝ → MetricOn G), Flow.Solution (initial G) g T ∧
      (∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in 𝓝[≥] (0 : ℝ),
        |systole G (g t)^2 - (1 - 4*t*∑ j, G.θ j^2)| ≤ B*t^2) ∧
      HasDerivWithinAt (fun t ↦ systole G (g t)^2) (-4 * ∑ j, G.θ j^2) (Ioi 0) 0 := by
  obtain ⟨T,g,h⟩ := flow_exists G
  exact ⟨initial_systole G,T,g,h,systole_estimate G h,systole_derivative G h⟩
end Katz.Twist
