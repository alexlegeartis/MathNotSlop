import Finite
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
open Set Metric MeasureTheory
open scoped RealInnerProductSpace
namespace RZ
variable {n : ℕ}

-- A support function described by its supporting points, without any
-- differentiability assumptions. This is equivalent to being the support
-- of its Wulff intersection once boundedness is established.
def IsSupport (h : F n) : Prop := ∀ u : S n, ∃ p : E n,
  ⟪p, (u : E n)⟫ = h u ∧ ∀ v : S n, ⟪p, (v : E n)⟫ ≤ h v

def Wulff (h : F n) : Set (E n) := {p | ∀ u : S n, ⟪p, (u : E n)⟫ ≤ h u}

def Face (h : F n) (u : S n) : Set (E n) := {p | p ∈ Wulff h ∧ ⟪p, (u : E n)⟫ = h u}

def Body (h : F n) : Prop := IsCompact (Wulff h) ∧ Convex ℝ (Wulff h) ∧
  (interior (Wulff h)).Nonempty ∧ (∀ p ∈ Wulff h, -p ∈ Wulff h) ∧ IsSupport h

-- The literal support maximum identity on the constructed convex body.
theorem support_max {h : F n} (hs : IsSupport h) (u : S n) :
    IsGreatest ((fun p : E n => ⟪p, (u : E n)⟫) '' Wulff h) (h u) := by
  obtain ⟨p,hp,hall⟩ := hs u
  exact ⟨⟨p,hall,hp⟩,by rintro _ ⟨q,hq,rfl⟩; exact hq u⟩

theorem Wulff_closed (h : F n) : IsClosed (Wulff h) := by
  have he : Wulff h = ⋂ u : S n, {p : E n | ⟪p,(u : E n)⟫ ≤ h u} := by ext p; simp [Wulff]
  rw [he]; exact isClosed_iInter fun u => isClosed_le (continuous_id.inner continuous_const) continuous_const

theorem Wulff_convex (h : F n) : Convex ℝ (Wulff h) := by
  intro x hx y hy a b ha hb hab u
  simp only [inner_add_left, real_inner_smul_left]
  calc
    a * ⟪x,(u : E n)⟫ + b * ⟪y,(u : E n)⟫ ≤ a * h u + b * h u :=
      add_le_add (mul_le_mul_of_nonneg_left (hx u) ha) (mul_le_mul_of_nonneg_left (hy u) hb)
    _ = h u := by rw [← add_mul,hab,one_mul]

theorem Wulff_symmetric {h : F n} (he : Even h) : ∀ p ∈ Wulff h, -p ∈ Wulff h := by
  intro p hp u
  have H := hp (-u)
  simpa [he u, inner_neg_left,inner_neg_right] using H

theorem Wulff_compact (hn : 0 < n) {h : F n} (hc : Continuous h) : IsCompact (Wulff h) := by
  obtain ⟨u,hu,hmax⟩ := isCompact_univ.exists_isMaxOn (show (univ : Set (S n)).Nonempty from ⟨pole hn,mem_univ _⟩) hc.continuousOn
  apply (isCompact_closedBall (0 : E n) (|h u|)).of_isClosed_subset (Wulff_closed h)
  intro p hp
  rw [mem_closedBall,dist_zero_right]
  by_cases hp0 : p = 0
  · simp [hp0]
  · let v := normalize p hp0
    have H := hp v
    have hpv : ⟪p, (v : E n)⟫ = ‖p‖ := by
      simp [v,real_inner_smul_right,real_inner_self_eq_norm_sq, pow_two, norm_ne_zero_iff.mpr hp0]
    rw [hpv] at H
    exact H.trans ((hmax (mem_univ v)).trans (le_abs_self _))

theorem Wulff_interior {h : F n} (hc : Continuous h) (hp : ∀ u, 0 < h u) :
    (interior (Wulff h)).Nonempty := by
  obtain ⟨r,hr,hmin⟩ := (isCompact_univ : IsCompact (univ : Set (S n))).exists_forall_le' hc.continuousOn
    (fun u _ => hp u)
  have hsub : ball (0 : E n) r ⊆ Wulff h := by
    intro p hp u
    have H : ‖p‖ < r := by simpa [mem_ball,dist_zero_right] using hp
    have H' : ⟪p,(u : E n)⟫ ≤ ‖p‖ := by simpa using real_inner_le_norm p (u : E n)
    exact H'.trans (H.le.trans (hmin u (mem_univ _)))
  exact ⟨0, interior_maximal hsub isOpen_ball (mem_ball_self hr)⟩

theorem body_of_positive {h : F n} (hn : 0 < n) (he : ES h) (hp : ∀ u, 0 < h u)
    (hs : IsSupport h) : Body h :=
  ⟨Wulff_compact hn he.continuous,Wulff_convex h,Wulff_interior he.continuous hp,Wulff_symmetric he.2,hs⟩

-- Support functions of cosine densities: the support point is the integral
-- of signed direction vectors. No external zonoid-support existence assumed.
def signChoice (t : ℝ) : ℝ := if 0 ≤ t then 1 else -1

theorem sign_mul_self (t : ℝ) : signChoice t * t = |t| := by
  by_cases ht : 0 ≤ t <;> simp [signChoice,ht,abs_of_nonneg,abs_of_neg,lt_of_not_ge]
theorem sign_mul_le (t s : ℝ) : signChoice t * s ≤ |s| := by
  by_cases ht : 0 ≤ t
  · simpa [signChoice,ht] using le_abs_self s
  · simpa [signChoice,ht] using neg_le_abs s

theorem cosine_support (sd : SurfaceData n) {g : F n} (hg : Continuous g) (gn : ∀ v, 0 ≤ g v) : IsSupport (C g) := by
  intro u
  let q : S n → E n := fun v => (signChoice (dot u v) * g v) • (v : E n)
  letI : IsFiniteMeasure (sigma n) := sd.finite
  have hm : Measurable (fun v : S n => signChoice (dot u v)) := by
    unfold signChoice
    exact measurable_const.ite (measurableSet_le measurable_const (continuous_dot u).measurable) measurable_const
  have hq : Integrable q (sigma n) := by
    have hi : Integrable g (sigma n) := hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    refine hi.mono' ((hm.mul hg.measurable).smul measurable_subtype_coe).aestronglyMeasurable ?_
    filter_upwards with v
    change ‖(signChoice (dot u v) * g v) • (v : E n)‖ ≤ g v
    have hs : |signChoice (dot u v)| = 1 := by unfold signChoice; split <;> norm_num
    simp [norm_smul,Real.norm_eq_abs,abs_mul,hs,abs_of_nonneg (gn v)]
  let p : E n := ∫ v, q v ∂sigma n
  refine ⟨p,?_,?_⟩
  · have H : ⟪p,(u : E n)⟫ = ∫ v, ⟪q v,(u : E n)⟫ ∂sigma n := by
      dsimp [p]; simpa only [innerSL_apply_apply,real_inner_comm] using ((innerSL ℝ (u : E n)).integral_comp_comm hq).symm
    rw [H]; unfold C
    apply integral_congr_ae; filter_upwards with v
    change ⟪(signChoice (dot u v) * g v) • (v : E n),(u : E n)⟫ = |dot u v| * g v
    rw [real_inner_smul_left, real_inner_comm (u : E n) (v : E n)]
    change (signChoice (dot u v) * g v) * dot u v = _
    rw [mul_right_comm,sign_mul_self]
  · intro w
    have H : ⟪p,(w : E n)⟫ = ∫ v, ⟪q v,(w : E n)⟫ ∂sigma n := by
      dsimp [p]; simpa only [innerSL_apply_apply,real_inner_comm] using ((innerSL ℝ (w : E n)).integral_comp_comm hq).symm
    rw [H]; unfold C
    have hi : Integrable (fun v => ⟪q v,(w : E n)⟫) (sigma n) := by
      simpa only [innerSL_apply_apply,real_inner_comm] using (innerSL ℝ (w : E n)).integrable_comp hq
    refine integral_mono hi (C_integrable sd hg w) ?_
    intro v
    change ⟪(signChoice (dot u v) * g v) • (v : E n),(w : E n)⟫ ≤ |dot w v| * g v
    rw [real_inner_smul_left,real_inner_comm (w : E n) (v : E n)]
    change (signChoice (dot u v) * g v) * dot w v ≤ _
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (sign_mul_le _ _) (gn v)

-- A Euclidean ball with positive radius has the constant support function.
theorem add_ball_support {h : F n} (hs : IsSupport h) {r : ℝ} (hr : 0 ≤ r) :
    IsSupport (fun u => h u + r) := by
  intro u; obtain ⟨p,hp,hle⟩ := hs u
  refine ⟨p + r • (u : E n), ?_,?_⟩
  · simp [inner_add_left, real_inner_smul_left, hp,inner_self_eq_one_of_norm_eq_one (norm_s u)]
  · intro v; rw [inner_add_left,real_inner_smul_left]
    exact add_le_add (hle v) (by change r * dot u v ≤ r; nlinarith [mul_le_mul_of_nonneg_left (dot_le u v) hr])

-- Smooth positive curvature expressed by the positive definite Hessian of
-- the one-homogeneous support function on the tangent space.
def homogeneous (h : F n) (p : E n) : ℝ := if hp : p = 0 then 0 else ‖p‖ * h (normalize p hp)

def PositiveHessian (h : F n) : Prop :=
  ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat) (homogeneous h) ({0}ᶜ : Set (E n)) ∧
    ∀ (u : S n) (v : E n), ⟪(u : E n),v⟫ = 0 → v ≠ 0 →
      0 < (fderiv ℝ (fderiv ℝ (homogeneous h)) (u : E n) v) v

-- Standard support/Hessian criterion, in its elementary consequence that
-- a C∞ support with a positive ball summand has strictly positive Hessian
-- on tangent vectors (see the exact cited lemma and application in CROSSWALK).
def RollingHessian (n : ℕ) : Prop := ∀ h : F n, Smooth h → ∀ r : ℝ, 0 < r →
  IsSupport (fun u => h u - r) → PositiveHessian h

end RZ
