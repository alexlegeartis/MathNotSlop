module

public import Variation
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-! Quantitative variation. We take two derivatives in time on a closed
interval, so the initial equation only needs a right derivative. -/
noncomputable section
open Set Filter Topology
namespace Katz
variable {m d : ℕ} {G : Model m d}

/-- Two applications of the mean-value bound, without a Taylor-series hypothesis. -/
lemma remainder {L C : ℝ} (hC : 0 ≤ C) {f v a : ℝ → ℝ}
    (hf : ∀ x ∈ Icc 0 L, HasDerivWithinAt f (v x) (Icc 0 L) x)
    (hv : ∀ x ∈ Icc 0 L, HasDerivWithinAt v (a x) (Icc 0 L) x)
    (ha : ∀ x ∈ Icc 0 L, |a x| ≤ C) {t : ℝ} (ht : t ∈ Icc 0 L) :
    |f t - (f 0 + t*v 0)| ≤ C*t^2 := by
  have sub : Icc 0 t ⊆ Icc 0 L := Icc_subset_Icc le_rfl ht.2
  have h : ∀ x ∈ Icc 0 t, HasDerivWithinAt (fun y ↦ f y - y*v 0) (v x - v 0) (Icc 0 t) x := by
    intro x hx
    simpa using! ((hf x (sub hx)).mono sub).sub
      (((hasDerivAt_id' x).mul_const (v 0)).hasDerivWithinAt)
  have hv' := norm_image_sub_le_of_norm_deriv_le_segment' hv
    (fun x hx ↦ by rw [Real.norm_eq_abs]; exact ha x (Ico_subset_Icc_self hx))
  have hb : ∀ x ∈ Ico 0 t, ‖v x - v 0‖ ≤ C*t := by
    intro x hx
    exact (hv' x (sub (Ico_subset_Icc_self hx))).trans
      (mul_le_mul_of_nonneg_left (by linarith [hx.2]) hC)
  have he := norm_image_sub_le_of_norm_deriv_le_segment' h hb t (right_mem_Icc.mpr ht.1)
  rw [Real.norm_eq_abs, zero_mul, sub_zero, sub_zero, mul_assoc, ← sq,
    sub_sub, add_comm (t * v 0)] at he
  exact he

/-- Hypotheses on a time family evaluated on individual velocities.
The initial equation uses the curvature expression calculated from the warp. -/
structure TimeData (G : Model m d) (g v a : ℝ → State m d → ℝ) (L C : ℝ) : Prop where
  duration : 0 < L
  nonneg : 0 ≤ C
  regular : ∀ t ∈ Icc 0 L, ∀ c : Lift G, ContinuousOn (fun s ↦ g t (c.state s)) (Icc 0 1)
  initial : ∀ (c : Lift G) s, s ∈ Icc (0 : ℝ) 1 → g 0 (c.state s) = c.speedSq s
  equation : ∀ (c : Lift G) s, s ∈ Icc (0 : ℝ) 1 → v 0 (c.state s) = -2*c.ric s
  first : ∀ (c : Lift G) s, s ∈ Icc (0 : ℝ) 1 → ∀ t ∈ Icc 0 L,
    HasDerivWithinAt (fun u ↦ g u (c.state s)) (v t (c.state s)) (Icc 0 L) t
  second : ∀ (c : Lift G) s, s ∈ Icc (0 : ℝ) 1 → ∀ t ∈ Icc 0 L,
    HasDerivWithinAt (fun u ↦ v u (c.state s)) (a t (c.state s)) (Icc 0 L) t
  bound : ∀ (c : Lift G) s, s ∈ Icc (0 : ℝ) 1 → ∀ t ∈ Icc 0 L,
    |a t (c.state s)| ≤ C*c.speedSq s

variable {g v a : ℝ → State m d → ℝ} {L C : ℝ}

/-- Uniform second-order control of the infimum itself, for each fixed model. -/
theorem quadratic_estimate (hg : TimeData G g v a L C) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      |least (G := G) (energy (g t)) - (1 - 4*t*∑ j, G.θ j ^ 2)| ≤
        (C + (2*G.K + C)^2)*t^2 := by
  have hi : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hsmall (x : ℝ) : ∀ᶠ t in 𝓝[>] (0 : ℝ), t*(2*x + C*t) < 1 :=
    (hi.mul ((hi.const_mul C).const_add (2*x))).eventually_lt_const (by simp)
  filter_upwards [self_mem_nhdsWithin, hi.eventually_lt_const hg.duration,
    hi.eventually_lt_const zero_lt_one, hsmall G.K, hsmall G.trace] with t ht hL h1 hK hT
  have hpos : 0 < t := ht
  have hI : t ∈ Icc 0 L := ⟨hpos.le,hL.le⟩
  have hC := hg.nonneg
  have herr (c : Lift G) : |energy (g t) c - affine t c| ≤ t * (C*t) * c.E := by
    apply energy_error c (hg.regular _ hI c)
    intro s hs
    have hsp : 0 ≤ c.speedSq s := add_nonneg (c.h_nonneg s) (c.vert_nonneg s)
    have h := remainder (mul_nonneg hC hsp) (hg.first c s hs)
      (hg.second c s hs) (hg.bound c s hs) hI
    rw [hg.initial c s hs, hg.equation c s hs] at h
    ring_nf at h ⊢
    exact h
  obtain ⟨lo,up⟩ := squeeze hpos (mul_nonneg hC hpos.le) hK hT herr
  have hw := pow_le_pow_left₀ (show 0 ≤ 2*G.K + C*t by have := G.K_nonneg; positivity)
    (add_le_add_right (mul_le_of_le_one_right hC h1.le) (2*G.K)) 2
  rw [Model.trace] at lo up
  rw [abs_le]
  constructor
  · linarith only [lo, mul_le_mul_of_nonneg_right hw (sq_nonneg t)]
  · linarith only [up, mul_nonneg (sq_nonneg (2*G.K + C)) (sq_nonneg t)]

end Katz
