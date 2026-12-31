import Body

noncomputable section
open Set Metric MeasureTheory
open scoped RealInnerProductSpace
namespace RZ
variable {n : ℕ}

-- A direct polynomial support certificate, avoiding any assumed stability
-- of a specifically constructed body.
theorem quadratic_support (ξ : S n) {A B : ℝ} (hB : 0 ≤ B) (hA : 2*B ≤ A) :
    IsSupport (fun u => A - B * dot ξ u ^ 2) := by
  intro u
  let t := dot ξ u
  let p : E n := (A+B*t^2) • (u : E n) - (2*B*t) • (ξ : E n)
  refine ⟨p,?_,?_⟩
  · change ⟪p,(u : E n)⟫ = A - B * dot ξ u ^ 2
    simp only [p,inner_sub_left,real_inner_smul_left,inner_self_eq_one_of_norm_eq_one (norm_s u),mul_one]
    change A + B*t^2 - 2*B*t*dot ξ u = _
    dsimp [t]; ring
  · intro v
    let s := dot ξ v
    let d := dot u v
    have H : |s-t| ≤ dist v u := by
      dsimp [s,t]; rw [dot_comm ξ v,dot_comm ξ u]; exact dot_change v u ξ
    have H2 : (s-t)^2 ≤ (dist v u)^2 := sq_le_sq.mpr (by rw [abs_of_nonneg dist_nonneg]; exact H)
    have Hd : (dist v u)^2 = 2*(1-d) := by
      change ‖(v : E n)-(u : E n)‖^2 = _
      rw [norm_sub_sq_real,norm_s,norm_s,real_inner_comm (u : E n) (v : E n)]
      change (1:ℝ)^2 - 2*d + 1^2 = 2*(1-d); ring
    have hd0 : 0 ≤ 1-d := sub_nonneg.mpr (dot_le u v)
    have Hb := mul_le_mul_of_nonneg_left (Hd ▸ H2) hB
    have H3 : 0 ≤ (A + B*t^2 - 2*B)*(1-d) := mul_nonneg (by nlinarith [mul_nonneg hB (sq_nonneg t)]) hd0
    change ⟪p,(v : E n)⟫ ≤ A-B*dot ξ v^2
    rw [show ⟪p,(v : E n)⟫ = (A+B*t^2)*d - 2*B*t*s by
      simp only [p,inner_sub_left,real_inner_smul_left]; rfl]
    change (A+B*t^2)*d - 2*B*t*s ≤ A-B*s^2
    nlinarith

theorem baseline_geometry (sd : SurfaceData n) (ri : RubinOdd n) (rh : RollingHessian n)
    (hn : 3 ≤ n) (ξ : S n) {δ : ℝ} (hδ : 0 < δ) (hsmall : δ < 1 / ((n : ℝ)+1)) :
    ES (C (fun u => base ξ u - δ)) ∧ Body (C (fun u => base ξ u - δ)) ∧
      PositiveHessian (C (fun u => base ξ u - δ)) := by
  let h : F n := C (fun u => base ξ u - δ)
  have he : ES h := ri.maps _ ((base_ES ξ).sub (ES.const δ))
  obtain ⟨c,hc,hcst,hbase⟩ := base_moment sd (by omega) ξ
  let B := c / ((n : ℝ)+1)
  let A := B * (n : ℝ) - δ*c
  have HB : 0 < B := div_pos hc (by positivity)
  have hnR : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hδc : δ*c < B := by
    have H := mul_lt_mul_of_pos_right hsmall hc
    dsimp [B]; calc δ*c < 1/((n:ℝ)+1)*c := H
         _ = c/((n:ℝ)+1) := by ring
  have HA : 2*B < A := by dsimp [A]; nlinarith [mul_nonneg HB.le (sub_nonneg.mpr hnR)]
  have hformula : h = (fun u => A-B*dot ξ u^2) := by
    have heq : (fun _ : S n => δ) = (fun _ : S n => δ * 1) := by funext u; simp
    unfold h; rw [C_sub sd (base_ES ξ).continuous continuous_const, heq, C_mul,hcst,hbase]
    funext u; dsimp [A,B]; ring
  have hs : IsSupport h := hformula ▸ quadratic_support ξ HB.le HA.le
  have hp : ∀ u, 0 < h u := by
    intro u; rw [hformula]
    have H : dot ξ u ^ 2 ≤ 1 := by calc dot ξ u ^ 2 ≤ (1:ℝ)^2 := sq_le_sq.mpr (by simpa using abs_dot_le ξ u)

                                       _ = 1 := by norm_num
    have H' := mul_le_mul_of_nonneg_left H HB.le
    dsimp; nlinarith
  let r := (A-2*B)/2
  have hr : 0 < r := by dsimp [r]; linarith
  have hrA : 2*B ≤ A-r := by dsimp [r]; linarith
  have hshift : (fun u => h u - r) = (fun u => (A-r)-B*dot ξ u^2) := by
    rw [hformula]; funext u; ring
  refine ⟨he,body_of_positive (by omega) he hp hs,rh h he.1 r hr ?_⟩
  rw [hshift]; exact quadratic_support ξ HB.le hrA

-- A strictly positive smooth cosine density gives a positive ball summand;
-- strict curvature is a generic support/Hessian conclusion, not an assumed
-- property of the constructed family.
theorem positive_geometry (sd : SurfaceData n) (ri : RubinOdd n) (rh : RollingHessian n)
    (hn : 0 < n) {g : F n} (hg : ES g) (hp : ∀ u, 0 < g u) :
    ES (C g) ∧ Body (C g) ∧ PositiveHessian (C g) := by
  obtain ⟨c,hc,hcst,hsecond⟩ := sd.moments
  obtain ⟨m,hm,hmin⟩ := (isCompact_univ : IsCompact (univ : Set (S n))).exists_forall_le' hg.continuous.continuousOn (fun u _ => hp u)
  let g' : F n := fun u => g u - m
  have hg' : ES g' := hg.sub (ES.const m)
  have hnon : ∀ u, 0 ≤ g' u := fun u => sub_nonneg.mpr (hmin u (mem_univ _))
  have hs' := cosine_support sd hg'.continuous hnon
  have he := ri.maps g hg
  let r := m*c
  have hr : 0 < r := mul_pos hm hc
  have hshift : C g' = (fun u => C g u-r) := by
    unfold g'; rw [C_sub sd hg.continuous continuous_const]
    have heq : (fun _ : S n => m) = (fun _ : S n => m*1) := by funext u; simp
    rw [heq,C_mul,hcst]
  have hplus : C g = (fun u => C g' u+r) := by rw [hshift]; funext u; simp
  have hs : IsSupport (C g) := by rw [hplus]; exact add_ball_support hs' hr.le
  have hpositive : ∀ u, 0 < C g u := by
    intro u; rw [hplus]; dsimp
    have H : 0 ≤ C g' u := integral_nonneg (fun v => mul_nonneg (abs_nonneg _) (hnon v))
    linarith
  refine ⟨he,body_of_positive hn he hpositive hs, rh (C g) he.1 r hr ?_⟩
  rw [← hshift]; exact hs'

end RZ
