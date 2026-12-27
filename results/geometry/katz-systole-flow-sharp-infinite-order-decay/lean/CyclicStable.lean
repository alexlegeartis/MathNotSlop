module

public import Rigidity
public import Stable

@[expose] public section

noncomputable section
open Real Set Module Manifold DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff RealInnerProductSpace
namespace Katz.Twist
variable {m d : ℕ} (G : Model m d)

open Filter Topology

/-- Embedding of one complex coordinate plane, in unit sphere coordinates. -/
def plane (d : ℕ) (j : Fin m) : ℂ →L[ℝ] Ambient m d := LinearMap.toContinuousLinearMap
  { toFun := fun z ↦ WithLp.toLp 2 (EuclideanSpace.single j z, 0)
    map_add' := fun a b ↦ by
      apply ambient_ext
      · intro i; by_cases hi : i = j <;> simp [hi]
      · simp
    map_smul' := fun a b ↦ by
      apply ambient_ext
      · intro i; by_cases hi : i = j <;> simp [hi]
      · simp }

theorem plane_norm (j : Fin m) (z : ℂ) : ‖plane d j z‖ = ‖z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [plane]

theorem rot_plane (j : Fin m) (k : ℤ) (z : ℂ) :
    rot G k (plane d j z) = plane d j (phase (k*G.θ j) 1 * z) := by
  apply ambient_ext
  · intro i; by_cases hi : i = j <;> simp [hi,rot,plane]
  · simp [rot,plane]

theorem phase_c1 (a : ℝ) : ContDiff ℝ 1 (phase a) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s ↦ (phase_deriv a s).differentiableAt,?_⟩
  rw [show deriv (phase a) = fun s ↦ (a : ℂ)*Complex.I*phase a s from
    funext fun s ↦ (phase_deriv a s).deriv]
  exact continuous_const.mul (phase_cont _)

def orbitPoint (k : ℤ) (s : ℝ) : S m d :=
  ⟨plane d G.top (phase (Katz.turn G k) s),by rw [Metric.mem_sphere,dist_zero_right,plane_norm,norm_phase]⟩

variable [NeZero m]
def orbitPath (k : ℤ) (hk : k ≠ 0) : Up G where
  path s := (orbitPoint G k s,(k:ℝ)*s)
  smooth := by
    have hs : ContMDiff 𝓘(ℝ) (𝓡 (dim m d)) 1 (orbitPoint G k) :=
      ((plane d G.top).contDiff.comp (phase_c1 (Katz.turn G k))).contMDiff.codRestrict_sphere
        (fun s ↦ (orbitPoint G k s).property)
    exact hs.prodMk ((contDiff_const.mul contDiff_id).contMDiff)
  k := k
  nz := hk
  closes := by
    apply Prod.ext
    · apply Subtype.ext
      change plane d G.top (phase (Katz.turn G k) 1) =
        rot G k (plane d G.top (phase (Katz.turn G k) 0))
      rw [rot_plane,phase_zero,mul_one,turn_spec]
    · change (k : ℝ)*1 = k*0 + (k:ℝ)
      ring

omit [NeZero m] in
theorem same_lift {G : Model m d} (p q : Lift G) (hk : p.k = q.k)
    (hz : p.z = q.z) (hw : p.w = q.w) (ht : p.τ = q.τ) : p = q := by
  have hd : p.dz = q.dz := by
    funext i s
    exact (p.zder i s).unique (hz.symm ▸ q.zder i s)
  have he : p.dw = q.dw := by
    funext i s
    exact (p.wder i s).unique (hw.symm ▸ q.wder i s)
  have hv : p.v = q.v := by
    funext s
    exact (p.τder s).unique (ht.symm ▸ q.τder s)
  cases p; cases q
  simp_all

theorem orbit_coords (k : ℤ) (hk : k ≠ 0) :
    (orbitPath G k hk).coords = helix G k hk := by
  refine same_lift (orbitPath G k hk).coords (helix G k hk) rfl ?_ ?_ rfl
  · funext i s
    by_cases h : i = G.top <;>
      simp [Up.coords,Up.pos,orbitPath,orbitPoint,plane,helix,h,mul_comm]
  · funext i s
    simp [Up.coords,Up.pos,orbitPath,orbitPoint,plane,helix]

/-- Stable length per winding on the actual cyclic covering. -/
def cyclicStable [NeZero d] : ℝ :=
  ⨅ p : Up G, (metricPathELength (initial G) p.project.val.path 0 1).toReal / |(p.k : ℝ)|

variable [NeZero d]

theorem cyclic_value : cyclicStable G = 1 / √(1 + G.U) := by
  have : Nonempty (Up G) := ⟨meridian G⟩
  have hl (p : Up G) : stable G ≤
      (metricPathELength (initial G) p.project.val.path 0 1).toReal / |(p.k : ℝ)| := by
    rw [← normalized_length G,p.project_length,p.coords_length]
    exact ciInf_le ⟨0, by
      rintro _ ⟨l,rfl⟩
      exact div_nonneg (length_nonneg _ _) (abs_nonneg _)⟩ p.coords
  apply le_antisymm _ (by rw [← stable_formula]; exact le_ciInf hl)
  have hc : 0 ≤ cyclicStable G := (sqrt_nonneg _).trans (le_ciInf hl)
  suffices hh : cyclicStable G ^ 2 ≤ 1 / (1 + G.U) by
    have he := sqrt_le_sqrt hh
    rwa [sqrt_sq hc,Real.sqrt_div zero_le_one,Real.sqrt_one] at he
  have ht : Tendsto (fun n : ℕ ↦ π^2 * G.R^2 / (n : ℝ)^2 + 1 / (1 + G.U))
      atTop (𝓝 (1 / (1 + G.U))) := by
    simpa using ((tendsto_const_nhds (x := π^2 * G.R^2)).div_atTop
      ((tendsto_pow_atTop (n := 2) (by decide)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))).add_const (1 / (1 + G.U))
  refine ge_of_tendsto ht ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hk : (n : ℤ) ≠ 0 := by omega
  have hu : cyclicStable G ≤ (metricPathELength (initial G)
      (orbitPath G n hk).project.val.path 0 1).toReal / |((orbitPath G n hk).k : ℝ)| :=
    ciInf_le ⟨stable G, by rintro _ ⟨p,rfl⟩; exact hl p⟩ (orbitPath G n hk)
  rw [Up.project_length, Up.coords_length, orbit_coords,show (orbitPath G n hk).k = n from rfl] at hu
  refine (pow_le_pow_left₀ hc hu 2).trans ?_
  rw [div_pow,sq_abs]
  have h := length_sq_le (metric_speed G) (helix G n hk)
  rw [show energy (stateMetric G) (helix G n hk) = _ from (helix G n hk).energy_eq,
    helix_energy] at h
  refine (div_le_div_of_nonneg_right h (sq_nonneg _)).trans ?_
  rw [Int.cast_natCast, add_div,div_right_comm ((n : ℝ)^2), div_self (by positivity)]
  have ha : (Katz.turn G n)^2 ≤ π^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_arg_le_pi _) _
  gcongr

end Katz.Twist
