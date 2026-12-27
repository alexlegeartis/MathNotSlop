module

public import Curvature

@[expose] public section

/-! The directional derivative of the actual infimum of energies. No minimizing
curve at a later time is needed. The same calculation works for every uniform
first-order perturbation with this initial tensor. -/
noncomputable section
open Set Real Filter Topology
namespace Katz
variable {m d : ℕ} {G : Model m d}

/-- Stability of the lower barrier under different rates of horizontal and
vertical contraction. The loss relative to b is quadratic in 1-a. -/
theorem Lift.support (c : Lift G) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) :
    b - (1-a)^2 ≤ a*c.H + b*c.V := by
  have hp : 0 < 1 + c.H := by linarith [c.H_nonneg]
  have hv : 2*a - a^2*(1+c.H) ≤ c.V := by
    apply le_trans _ c.barrier
    rw [le_div_iff₀ hp]
    nlinarith only [sq_nonneg (1-a*(1+c.H))]
  have hba : b*a^2 ≤ a :=
    (mul_le_of_le_one_left (sq_nonneg _) hb.2).trans (by nlinarith [ha.1, ha.2])
  nlinarith only [mul_le_mul_of_nonneg_left hv hb.1, mul_le_mul_of_nonneg_right hba c.H_nonneg,
    mul_le_of_le_one_left (sq_nonneg (1-a)) hb.2]

/-- The affine variation defined by the warped Ricci expression. -/
def affine (t : ℝ) (c : Lift G) := c.E - 2*t*c.totalRic

theorem squeeze {t e : ℝ} (ht : 0 < t) (he : 0 ≤ e)
    (ha : t*(2*G.K + e) < 1) (hb : t*(2*G.trace + e) < 1)
    {F : Lift G → ℝ} (hF : ∀ c, |F c - affine t c| ≤ t*e*c.E) :
    1 - t*(2*G.trace + e) - (t*(2*G.K + e))^2 ≤ least F ∧
    least F ≤ 1 - 2*t*G.trace + t*e := by
  have h₁ : 1 - t*(2*G.K + e) ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr ha.le, sub_le_self _ (mul_nonneg ht.le (by linarith [G.K_nonneg]))⟩
  have h₂ : 1 - t*(2*G.trace + e) ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr hb.le, sub_le_self _ (mul_nonneg ht.le (by linarith [G.trace_nonneg]))⟩
  have low (c : Lift G) : 1 - t*(2*G.trace + e) - (t*(2*G.K + e))^2 ≤ F c := by
    have h := c.support h₁ h₂
    rw [sub_sub_cancel] at h
    refine h.trans ?_
    have l := (abs_le.mp (hF c)).1
    unfold affine Lift.E at l
    linarith only [l, mul_le_mul_of_nonneg_left c.totalRic_le ht.le]
  refine ⟨le_ciInf low, le_trans (ciInf_le (f := F) ⟨1 - t*(2*G.trace + e) - (t*(2*G.K + e))^2, ?_⟩ (pole G)) ?_⟩
  · rintro _ ⟨c,rfl⟩
    exact low c
  · have u := (abs_le.mp (hF (pole G))).2
    rw [affine, pole_energy, Lift.pole_totalRic] at u
    linarith

/-- Uniformity here concerns the relative variation of each curve's energy.
No bound on, or differentiability of, their infimum is assumed. -/
theorem least_derivative (F : ℝ → Lift G → ℝ) (h₀ : F 0 = Lift.E)
    (ε : ℝ → ℝ) (hε : Tendsto ε (𝓝[>] 0) (𝓝 0))
    (hr : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ c : Lift G,
      |F t c - affine t c| ≤ t * |ε t| * c.E) :
    HasDerivWithinAt (fun t ↦ least (F t)) (-4 * ∑ j, G.θ j ^ 2) (Ioi 0) 0 := by
  have hi : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have he : Tendsto (fun t ↦ |ε t|) (𝓝[>] 0) (𝓝 0) := by simpa using hε.abs
  have ht (x : ℝ) : ∀ᶠ t in 𝓝[>] (0 : ℝ), t*(2*x + |ε t|) < 1 :=
    (hi.mul (he.const_add (2*x))).eventually_lt_const (by simp)
  have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hs : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      -2*G.trace - |ε t| - t*(2*G.K + |ε t|)^2 ≤ slope (fun t ↦ least (F t)) 0 t ∧
      slope (fun t ↦ least (F t)) 0 t ≤ -2*G.trace + |ε t| := by
    filter_upwards [hp, ht G.K, ht G.trace, hr] with t ht ha hb hr
    obtain ⟨l,u⟩ := squeeze ht (abs_nonneg _) ha hb hr
    rw [slope_def_field, h₀, initial_minimum, sub_zero, le_div_iff₀ ht, div_le_iff₀ ht]
    constructor <;> linarith
  rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi,
    show (-4 : ℝ) * ∑ j, G.θ j ^ 2 = -2*G.trace by unfold Model.trace; ring]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ ?_ (hs.mono fun _ h ↦ h.1)
    (hs.mono fun _ h ↦ h.2)
  · simpa using (he.const_sub (-2*G.trace)).sub (hi.mul ((he.const_add (2*G.K)).pow 2))
  · simpa using he.const_add (-2*G.trace)

/-- No time-dependent premise. This is a directional derivative, not a solution
of the Ricci-flow PDE. -/
theorem affine_derivative (G : Model m d) :
    HasDerivWithinAt (fun t ↦ least (G := G) (affine t)) (-4 * ∑ j, G.θ j ^ 2) (Ioi 0) 0 := by
  refine least_derivative affine (by ext c; simp [affine]) (fun _ ↦ 0) tendsto_const_nhds ?_
  exact Eventually.of_forall fun t c ↦ by simp

end Katz
