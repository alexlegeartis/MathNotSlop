module

public import HorizontalParallel
public import CyclicStable

@[expose] public section

noncomputable section
open Real Set Module Manifold DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff RealInnerProductSpace
namespace Katz.Twist
variable {m d : ℕ} (G : Model m d)

open DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction

variable [NeZero m]
theorem normal_iff (x : Cover m d) (v : TangentSpace (model m d) (proj G x)) :
    (initial G).inner (proj G x) v (dπ G x (ver x)) = 0 ↔
      ∃ u : SV x.1, dπ G x (hor x u) = v := by
  obtain ⟨w,rfl⟩ := ((proj_local G x).mfderivToContinuousLinearEquiv (by simp)).surjective v
  change (initial G).inner (proj G x) (dπ G x w) (dπ G x (ver x)) = 0 ↔
    ∃ u : SV x.1, dπ G x (hor x u) = dπ G x w
  rw [← dπ_inner]
  constructor
  · intro h
    have hh := congrArg (fun y ↦ (coverMetric G).inner x y (ver x)) (split x w)
    simp only [map_add,add_apply,map_smul,smul_apply,smul_eq_mul,vv,h] at hh
    erw [hv G x w.1,zero_add] at hh
    have h0 := (mul_eq_zero.mp hh.symm).resolve_right (sq_pos_of_pos (warp_pos G x.1)).ne'
    have hw := split x w
    rw [h0,zero_smul,add_zero] at hw
    exact ⟨w.1,congrArg (dπ G x) hw.symm⟩
  · rintro ⟨u,hu⟩
    rw [dπ_inner,← hu,← dπ_inner,hv]

variable {G}

theorem Up.active_plane (p : Up G) (hp : p.length (initial G) = 1)
    (j : Fin m) (hj : G.θ j ≠ 0) (z : ℂ) : ∃ v : SV (p.path 0).1,
      D (p.path 0).1 v = plane d j z := by
  let x := (p.path 0).1
  have he := ((p.coords.shortest (p.coords_length.symm.trans hp)).2.2 0
    (by simp)).2.2 j hj
  have hz : x.val.fst j = 0 :=
    (smul_eq_zero.mp (show G.R • x.val.fst j = 0 from he)).resolve_left G.pos.ne'
  have hu : plane d j z ∈ (ℝ ∙ x.val)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right,real_inner_comm]
    simp only [plane,WithLp.prod_inner_apply,PiLp.inner_apply]
    rw [Finset.sum_eq_single j]
    · simp [hz]
    · intro i _ hi; simp [hi]
    · simp
  refine ⟨(dInclEquiv (n := dim m d) x).symm ⟨plane d j z,hu⟩,?_⟩
  rw [D, ← dInclEquiv_coe, ContinuousLinearEquiv.apply_symm_apply]

set_option synthInstance.maxHeartbeats 130000 in
set_option maxHeartbeats 800000 in
theorem Up.return (p : Up G) (hp : p.length (initial G) = 1) (Y : SphereField m d) :
    ∃ w : SV (p.path 0).1, p.field Y 1 = dπ G (p.path 0) (hor (p.path 0) w) ∧
      D (p.path 0).1 w = rot G (-p.k) (D (p.path 0).1 (Y (p.path 0).1)) := by
  let k := shift G (-p.k)
  have he : k • p.path 1 = p.path 0 := by
    rw [p.closes]
    exact inv_smul_smul (shift G p.k) (p.path 0)
  have hf : (p.path 1).1 = (p.path 0).1 := ((p.rigidity hp).2 1 (by simp)).1
  let v := Y (p.path 1).1
  have h := dπ_shift G k (p.path 1) (hor (p.path 1) v)
  erw [shift_mfderiv] at h
  have hc : ∃ w : SV (k • p.path 1).1, p.field Y 1 =
      dπ G (k • p.path 1) (hor (k • p.path 1) w) ∧
      D (k • p.path 1).1 w = rot G (-p.k) (D (p.path 1).1 (Y (p.path 1).1)) :=
    ⟨mfderiv (𝓡 (dim m d)) (𝓡 (dim m d)) (turn G (-p.k)) (p.path 1).1 v, h.symm,
      dIncl_turn G (-p.k) _ v⟩
  rw [he,hf] at hc
  exact hc

/-- On every shortest loop, the normal return operator is the restriction
of the inverse deck rotation. The operator here is the Levi-Civita parallel
transport on the quotient itself. -/
theorem Up.holonomy (p : Up G) (hp : p.length (initial G) = 1)
    (hc : ContMDiff 𝓘(ℝ) (model m d) (2 : ℕ∞) (proj G ∘ p.path))
    (v : SV (p.path 0).1) :
    ∃ w : SV (p.path 0).1, D (p.path 0).1 w = rot G (-p.k) (D (p.path 0).1 v) ∧
      parallelTransportLinearEquivOnIcc (initial G) (proj G ∘ p.path) hc zero_lt_one
        (dπ G (p.path 0) (hor (p.path 0) v)) = dπ G (p.path 0) (hor (p.path 0) w) := by
  obtain ⟨Y,hY⟩ := ContMDiffSection.exists_eq_at (I := 𝓡 (dim m d))
    (F := EuclideanSpace ℝ (Fin (dim m d))) (V := (TangentSpace (𝓡 (dim m d)) : S m d → Type))
    (n := (⊤ : ℕ∞)) (p.path 0).1 v
  obtain ⟨w,hw,hD⟩ := p.return hp Y
  rw [hY] at hD
  refine ⟨w,hD,?_⟩
  rw [← hY]
  exact (p.transport hp Y hc).trans hw

theorem meridian_length (G : Model m d) : (meridian G).length (initial G) = 1 := by
  have hs (s : ℝ) : (meridian G).sq (initial G) s = 1 := by
    rw [Up.sq,upMetric,initial_pull,meridian_vel]
    change (coverMetric G).inner (north G,s) (ver (north G,s)) (ver (north G,s)) = _
    rw [vv]; simp [warp_north]
  simp [Up.length,hs]

theorem meridian_smooth (G : Model m d) :
    ContMDiff 𝓘(ℝ) (model m d) (2 : ℕ∞) (proj G ∘ (meridian G).path) :=
  ((proj_local G).contMDiff.of_le (by simp)).comp (contMDiff_const.prodMk contMDiff_id)

end Katz.Twist
