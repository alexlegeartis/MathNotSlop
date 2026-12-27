module

public import ActualFlow
public import PoleGeodesic

@[expose] public section

noncomputable section
open Real Set Module Manifold DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff RealInnerProductSpace Topology
namespace Katz.Twist
variable {m d : ℕ} (G : Model m d)

open Filter DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction

variable [NeZero m] [NeZero d]

theorem projects_onto (c : Essential G) : ∃ p : Up G, p.project = c := by
  obtain ⟨p,hp⟩ := all_lift c
  refine ⟨p,Subtype.ext ?_⟩
  generalize p.project.val = a at hp ⊢
  generalize c.val = b at hp ⊢
  cases a; cases b
  simp_all

theorem essential_infinite (c : Essential G) : ¬ IsOfFinOrder (c.val.cls G) := by
  obtain ⟨p,rfl⟩ := projects_onto G c
  exact p.infinite

/-- Conditions on the initial geometry, all proved below. The winding and
parallel transport assertions range over *all* shortest representatives.
The upstream parallel transport operator takes a C² base curve. -/
structure InitialGeometry : Prop where
  ordinary : systole G (initial G) = 1
  stable : cyclicStable G = 1 / √(1 + G.R^2 * (G.θ G.top)^2)
  essential : ∃ c : Essential G, c.val.path = poleLoop G
  smooth : ContMDiff 𝓘(ℝ) (model m d) ∞ (poleLoop G)
  period : Function.Periodic (poleLoop G) 1
  shortest : (metricPathELength (initial G) (poleLoop G) 0 1).toReal = 1
  unitSpeed : ∀ t,
    let v := mfderiv 𝓘(ℝ) (model m d) (poleLoop G) t 1
    (initial G).inner (poleLoop G t) v v = 1
  geodesic : ∀ t, Geodesic.Equation.HasGeodesicEquationAt (initial G) (poleLoop G) t
  infinite : ∀ c : Essential G, ¬ IsOfFinOrder (c.val.cls G)
  allShortest : ∀ c : Essential G,
    (metricPathELength (initial G) c.val.path 0 1).toReal = 1 →
    ∃ p : Up G, p.project = c ∧ (p.k = 1 ∨ p.k = -1) ∧
      (∀ a : FundamentalGroup (Space G) (proj G (p.path 0)), ∃ n : ℤ,
        (p.project.val.cls G)^n = a) ∧
      (∀ (j : Fin m), G.θ j ≠ 0 → ∀ z : ℂ, ∃ v : SV (p.path 0).1,
        D (p.path 0).1 v = plane d j z) ∧
      ∀ (hc : ContMDiff 𝓘(ℝ) (model m d) (2 : ℕ∞) (proj G ∘ p.path)) (v : SV (p.path 0).1),
        ∃ w : SV (p.path 0).1, D (p.path 0).1 w = rot G (-p.k) (D (p.path 0).1 v) ∧
          parallelTransportLinearEquivOnIcc (initial G) (proj G ∘ p.path) hc zero_lt_one
            (dπ G (p.path 0) (hor (p.path 0) v)) = dπ G (p.path 0) (hor (p.path 0) w)

theorem initial_geometry : InitialGeometry G := by
  refine ⟨initial_systole G,cyclic_value G,⟨(meridian G).project,rfl⟩,
    (proj_local G).contMDiff.comp (meridian_infty G),pole_periodic G,?_,pole_unit G,pole_geodesic G,
    essential_infinite G,?_⟩
  · exact ((meridian G).project_length (initial G)).trans (meridian_length G)
  · intro c hc
    obtain ⟨p,rfl⟩ := projects_onto G c
    rw [p.project_length] at hc
    exact ⟨p,rfl,(p.rigidity hc).1,p.generates hc,p.active_plane hc,p.holonomy hc⟩

/-- Realization in all dimensions n ≥ 3 on the smooth compact twisted
quotient. The metric, loop length and Ricci-flow PDE are intrinsic. -/
theorem prescribed_ricci_flow (n : ℕ) (hn : 3 ≤ n)
    (θ : Fin ((n-1)/2) → ℝ) (hθ : ∀ j, θ j ∈ Icc (0 : ℝ) π)
    (R : ℝ) (hR : 0 < R) (hsmall : ∀ j, R * θ j ≤ 1) :
    letI : NeZero ((n-1)/2) := ⟨by omega⟩
    letI : NeZero (n - 2*((n-1)/2)) := ⟨by omega⟩
    ∃ q : Model ((n-1)/2) (n - 2*((n-1)/2)), q.θ = θ ∧ q.R = R ∧ InitialGeometry q ∧
      ∃ (T : ℝ) (g : ℝ → MetricOn q), Flow.Solution (initial q) g T ∧
        (∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in 𝓝[≥] (0 : ℝ),
          |systole q (g t)^2 - (1 - 4*t*∑ j, θ j^2)| ≤ B*t^2) ∧
        HasDerivWithinAt (fun t ↦ systole q (g t)^2) (-4 * ∑ j, θ j^2) (Ioi 0) 0 := by
  let : NeZero ((n-1)/2) := ⟨by omega⟩
  let : NeZero (n - 2*((n-1)/2)) := ⟨by omega⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ θ Finset.univ_nonempty
  let q : Model ((n-1)/2) (n - 2*((n-1)/2)) :=
    ⟨θ,fun j ↦ (hθ j).1,fun j ↦ (hθ j).2,i,fun j ↦ hi j (Finset.mem_univ _),
      ⟨0,by omega⟩,R,hR,hsmall i⟩
  exact ⟨q,rfl,rfl,initial_geometry q,(realization q).2⟩

/-- A nonzero rotation gives a strict decrease on a punctured right neighbourhood. -/
theorem systole_decreases {T : ℝ} {g : ℝ → MetricOn G}
    (h : Flow.Solution (initial G) g T) (hp : 0 < ∑ j, G.θ j ^ 2) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), t < T ∧ systole G (g t) < systole G (initial G) := by
  have hd := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp (systole_derivative G h)
  have hn : -4 * ∑ j, G.θ j ^ 2 < 0 := mul_neg_of_neg_of_pos (by norm_num) hp
  have hi : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hi.eventually_lt_const h.positive,
    hd.eventually_lt_const hn] with t ht ht' hs
  have ht0 : 0 < t := ht
  rw [slope_def_field,h.start,initial_systole,sub_zero,div_lt_iff₀ ht0] at hs
  exact ⟨ht',by rw [initial_systole]; nlinarith⟩

theorem half_turn_decay (n : ℕ) (hn : 3 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    letI : NeZero ((n-1)/2) := ⟨by omega⟩
    letI : NeZero (n - 2*((n-1)/2)) := ⟨by omega⟩
    ∃ q : Model ((n-1)/2) (n - 2*((n-1)/2)), (∀ j, q.θ j = π) ∧ InitialGeometry q ∧
      0 < 1 - cyclicStable q ∧ 1 - cyclicStable q < δ ∧
      ∃ (T : ℝ) (g : ℝ → MetricOn q), Flow.Solution (initial q) g T ∧
        HasDerivWithinAt (fun t ↦ systole q (g t)^2)
          (-4 * π^2 * (((n-1)/2 : ℕ) : ℝ)) (Ioi 0) 0 ∧
        ∀ᶠ t in 𝓝[>] (0 : ℝ), t < T ∧ systole q (g t) < systole q (initial q) := by
  let : NeZero ((n-1)/2) := ⟨by omega⟩
  let : NeZero (n - 2*((n-1)/2)) := ⟨by omega⟩
  have hi : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ht := (hi.mul_const π).eventually_lt_const (show 0 * π < 1 by simp)
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨R,hR,hb,hg⟩ := (hpos.and (ht.and ((gap_limit π).eventually_lt_const hδ))).exists
  obtain ⟨q,hθ,hq,geo,T,g,hg',_,hd⟩ := prescribed_ricci_flow n hn (fun _ ↦ π)
    (fun _ ↦ ⟨pi_pos.le,le_rfl⟩) R hR (fun _ ↦ hb.le)
  have hv := geo.stable
  rw [hθ,hq] at hv
  refine ⟨q,fun j ↦ congrFun hθ j,geo,?_,by rw [hv]; exact hg,T,g,hg',?_,?_⟩
  · rw [hv,sub_pos,div_lt_one (by positivity), Real.lt_sqrt zero_le_one]
    have hh : 0 < R^2 * π^2 := by positivity
    linarith
  · simpa [mul_assoc,mul_comm,mul_left_comm] using hd
  · apply systole_decreases q hg'
    rw [hθ]
    exact Finset.sum_pos (fun _ _ ↦ by positivity) Finset.univ_nonempty

end Katz.Twist
