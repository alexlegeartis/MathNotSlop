module

public import AmbientTrace
public import DifferentialGeometry.Geometry.Metric.Sphere.Round.ProjectedConnection
public import DifferentialGeometry.Geometry.Curvature.Bochner.OrthonormalFrameTrace

@[expose] public section

noncomputable section
open Real Set Module Manifold DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff RealInnerProductSpace
namespace Katz.Twist
variable {m d : ℕ} (G : Model m d)

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
variable [NeZero m]

abbrev TV (x : Cover m d) := TangentSpace (model m d) x
abbrev SV (x : S m d) := TangentSpace (𝓡 (dim m d)) x
abbrev hor (x : Cover m d) (v : SV x.1) : TV x := (v,0)
abbrev ver (x : Cover m d) : TV x := (0,1)

theorem vv (x : Cover m d) : (coverMetric G).inner x (ver x) (ver x) = warp G x.1 ^ 2 := by
  erw [cover_inner, map_zero]
  simp

theorem hv (x : Cover m d) (v : SV x.1) : (coverMetric G).inner x (hor x v) (ver x) = 0 := by
  erw [cover_inner, map_zero]
  simp

theorem hh (x : Cover m d) (v w : SV x.1) :
    (coverMetric G).inner x (hor x v) (hor x w) =
    G.R ^ 2 * ⟪dIncl (n := dim m d) x.1 v, dIncl (n := dim m d) x.1 w⟫ := by
  erw [cover_inner]
  simp

theorem split (x : Cover m d) (v : TV x) :
    v = hor x v.1 + (v.2 : ℝ) • ver x := by
  change (v.1,v.2) = (v.1,(0 : ℝ)) + (v.2 : ℝ) • ((0 : EuclideanSpace ℝ (Fin (dim m d))), (1 : ℝ))
  simp

abbrev OB (m d : ℕ) := OrthonormalBasis (Fin (N m d)) ℝ (Ambient m d)

variable {G} {x : Cover m d} {B : OB m d}

def vec (G : Model m d) (hx : B 0 = x.1.val) (i : Fin (N m d)) (hi : i ≠ 0) : SV x.1 :=
  (dInclEquiv (n := dim m d) x.1).symm
    ⟨G.R⁻¹ • B i, by
      apply Submodule.smul_mem
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, ← hx]
      exact B.orthonormal.2 (Ne.symm hi)⟩

theorem vec_apply (G : Model m d) (hx : B 0 = x.1.val) (i : Fin (N m d)) (hi : i ≠ 0) :
    dIncl (n := dim m d) x.1 (vec G hx i hi) = G.R⁻¹ • B i := by
  rw [← dInclEquiv_coe, vec, ContinuousLinearEquiv.apply_symm_apply]

def frame (G : Model m d) (hx : B 0 = x.1.val) (i : Fin (N m d)) : TV x :=
  if hi : i = 0 then (warp G x.1)⁻¹ • ver x else hor x (vec G hx i hi)

theorem frame_orthonormal (G : Model m d) (hx : B 0 = x.1.val) (i j : Fin (N m d)) :
    (coverMetric G).inner x (frame G hx i) (frame G hx j) =
      if i = j then (1 : ℝ) else 0 := by
  unfold frame
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 0
    · subst j
      simp only [↓reduceDIte, ↓reduceIte,
        map_smul, smul_apply, smul_eq_mul, vv]
      have h := (warp_pos G x.1).ne'
      field_simp
    · rw [(coverMetric G).symm]
      simp only [hj,Ne.symm hj, ↓reduceDIte, ↓reduceIte,map_smul,smul_eq_mul,hv,mul_zero]
  · by_cases hj : j = 0
    · subst j
      simp only [hi, ↓reduceDIte, ↓reduceIte,map_smul,smul_eq_mul,hv,mul_zero]
    · simp only [hi,hj, ↓reduceDIte, hh, vec_apply,real_inner_smul_left, real_inner_smul_right,
        orthonormal_iff_ite.mp B.orthonormal]
      have h := G.pos.ne'
      field_simp

theorem trace_frame (G : Model m d) (hx : B 0 = x.1.val) (v w : TV x) :
    ricciTensor (coverMetric G) x v w = ∑ i,
      (coverMetric G).inner x (riemannOp (leviCivitaConnection (coverMetric G)) x
        (frame G hx i) v w) (frame G hx i) :=
  ricciTensor_eq_orthonormal_trace (coverMetric G) x v w (frame G hx) (frame_orthonormal G hx)

end Katz.Twist
