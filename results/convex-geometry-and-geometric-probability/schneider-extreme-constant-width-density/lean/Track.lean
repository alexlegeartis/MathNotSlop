import Firm
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
open Filter Set
open scoped InnerProductSpace Topology
namespace CW
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- A projectively embedded, regular, smooth arc (globally defined so there are no boundary derivative ambiguities). -/
structure Arc (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  u : ℝ→E
  unit : ∀ t, ‖u t‖=1
  smooth : ContDiff ℝ 2 u
  regular : ∀ t, deriv u t ≠ 0
  injective : Function.Injective u
  not_opp : ∀ t s, u t ≠ -u s
  L : ℝ
  length_pos : 0<L
def Arc.dir (A : Arc E) (t : ℝ) : U E := ⟨A.u t,A.unit t⟩
def Arc.flip (A : Arc E) : Arc E where
  u := fun t => -A.u t
  unit := fun t => by simp [A.unit t]
  smooth := A.smooth.neg
  regular := by
    intro t; change deriv (-A.u) t ≠ 0; rw [deriv.neg]; exact neg_ne_zero.mpr (A.regular t)
  injective := by
    intro s t h; exact A.injective (neg_inj.mp h)
  not_opp := by
    intro s t h
    simp only [neg_neg] at h
    exact A.not_opp t s h.symm
  L := A.L
  length_pos := A.length_pos
noncomputable def gap (u x : ℝ→E) (t : ℝ) : ℝ :=
  ⟪deriv x t,deriv u t⟫_ℝ-‖deriv x t‖^2
theorem gap_continuous {u x : ℝ→E} (hu : ContDiff ℝ 2 u) (hx : ContDiff ℝ 2 x) :
    Continuous (gap u x) := by
  have H := hu.continuous_deriv (by decide)
  have J := hx.continuous_deriv (by decide)
  exact (J.inner H).sub (J.norm.pow 2)
theorem gap_pos {f : U E→E} (hf : Selector f) {θ : ℝ} (ht : 0<θ) (ht' : θ≤1)
    (A : Arc E) (hx : ContDiff ℝ 2 (fun t => round f θ (A.dir t))) :
    ∀ t, 0<gap A.u (fun t => round f θ (A.dir t)) t := by
  intro t
  have H := (A.smooth.differentiable (by decide) t).hasDerivAt
  have J := (hx.differentiable (by decide) t).hasDerivAt
  exact derivative_gap θ ht ht' (A.regular t) (derivative_center H J
    (fun s => round_center hf θ ht' (A.dir s) (A.dir t)))
theorem gap_flip {f : U E→E} (hf : Selector f) (A : Arc E)
    (hx : ContDiff ℝ 2 (fun t => f (A.dir t))) :
    gap A.flip.u (fun t => f (A.flip.dir t)) = gap A.u (fun t => f (A.dir t)) := by
  have he : (fun t => f (A.flip.dir t)) = (fun t => f (A.dir t))-A.u := by
    funext t
    change f (opp (A.dir t)) = f (A.dir t)-A.u t
    change f (opp (A.dir t))=f (A.dir t)-(A.dir t).val
    rw [←hf.1 (A.dir t)]; abel
  funext t
  unfold gap
  rw [he,deriv_sub (hx.differentiable (by decide) t) (A.smooth.differentiable (by decide) t)]
  change ⟪deriv (fun t=>f (A.dir t)) t-deriv A.u t, deriv (-A.u) t⟫_ℝ-‖_‖^2=_
  rw [deriv.neg,inner_neg_right,inner_sub_left,norm_sub_sq_real,
      real_inner_self_eq_norm_sq]
  ring
theorem cross_unit {f : U E→E} (hf : Selector f) (hfi : Function.Injective f) (u v : U E)
    (hne : v≠opp u) : ‖f u-f v‖<1 := by
  refine lt_of_le_of_ne (hf.2 u v) ?_
  intro h
  let w : U E := ⟨f u-f v,h⟩
  have hw : f w-f (opp w)=w.val := hf.1 w
  have hx : f u=f w ∧ f v=f (opp w) := by
    -- use direct two-pair calculation on range f, no dimensional assumptions.
    have h1 := inner_le_unit w (f u-f (opp w)) (hf.2 u (opp w))
    have h2 := inner_le_unit w (f w-f v) (hf.2 w v)
    have h3 := congrArg (fun x : E => ⟪w.val,x⟫_ℝ) hw
    have h4 : f u-f v=w.val := rfl
    have h4' := congrArg (fun x : E => ⟪w.val,x⟫_ℝ) h4
    simp only [inner_sub_right,real_inner_self_eq_norm_sq,w.property,one_pow] at h1 h2 h3 h4'
    have h5 : ⟪w.val,f u-f (opp w)⟫_ℝ=1 := by rw [inner_sub_right]; linarith
    have h6 := inner_eq_unit w _ (hf.2 u (opp w)) h5
    constructor
    · rw [←hw] at h6; exact sub_left_inj.mp h6
    · rw [←h4] at h6; exact (sub_right_inj.mp h6).symm
  exact hne (by rw [hfi hx.1,hfi hx.2])
noncomputable def baseCross (x y : ℝ→E) (t h : ℝ) : ℝ :=
  ‖x t-y (t+h)‖^2
noncomputable def crossD2 (x y : ℝ→E) (t h : ℝ) : ℝ :=
  2*‖deriv y (t+h)‖^2-2*⟪x t-y (t+h),deriv (deriv y) (t+h)⟫_ℝ
noncomputable def crossD1 (x y : ℝ→E) (t h : ℝ) : ℝ :=
  -2*⟪x t-y (t+h),deriv y (t+h)⟫_ℝ
theorem cross_derivatives {x y : ℝ→E} (hy : ContDiff ℝ 2 y) (t h : ℝ) :
    HasDerivAt (baseCross x y t) (crossD1 x y t h) h ∧
    HasDerivAt (crossD1 x y t) (crossD2 x y t h) h := by
  have hy' := (hy.differentiable (by decide) (t+h)).hasDerivAt
  have hdy := (hy.differentiable_deriv_two (t+h)).hasDerivAt
  have hshift : HasDerivAt (fun h => t+h) 1 h := (hasDerivAt_id' h).const_add t
  have V : HasDerivAt (fun h => x t-y (t+h)) (-deriv y (t+h)) h := by
    have H := (hasDerivAt_const h (x t)).sub (hy'.scomp h hshift)
    rw [one_smul,zero_sub] at H
    exact H
  have dV : HasDerivAt (fun h => deriv y (t+h)) (deriv (deriv y) (t+h)) h := by
    have H := hdy.scomp h hshift
    rw [one_smul] at H
    exact H
  constructor
  · have H := V.inner ℝ V
    have J := H.congr_deriv (show ⟪x t-y (t+h),-deriv y (t+h)⟫_ℝ +
      ⟪-deriv y (t+h),x t-y (t+h)⟫_ℝ = crossD1 x y t h by
      rw [inner_neg_right,inner_neg_left,real_inner_comm (x t-y (t+h)) (deriv y (t+h)),crossD1]; ring)
    have eqn : (fun r => ⟪x t-y (t+r),x t-y (t+r)⟫_ℝ)=baseCross x y t := by
      funext r; exact real_inner_self_eq_norm_sq _
    rw [eqn] at J
    exact J
  · have H := (V.inner ℝ dV).const_mul (-2)
    have E : (-2:ℝ)*(⟪x t-y (t+h),deriv (deriv y) (t+h)⟫_ℝ +
          ⟪-deriv y (t+h),deriv y (t+h)⟫_ℝ)=crossD2 x y t h := by
      rw [inner_neg_left,real_inner_self_eq_norm_sq,crossD2]; ring
    rw [E] at H
    exact H
theorem cross_origin {f : U E→E} (hf : Selector f) (A : Arc E)
    (hx : ContDiff ℝ 2 (fun t => f (A.dir t))) (t : ℝ) :
    let x := fun t => f (A.dir t)
    let y := fun t => f (opp (A.dir t))
    baseCross x y t 0=1 ∧ crossD1 x y t 0=0 ∧
       crossD2 x y t 0= -2*gap A.u x t := by
  dsimp only
  let x := fun t => f (A.dir t)
  let y := fun t => f (opp (A.dir t))
  have he : y=x-A.u := by
    funext s
    change f (opp (A.dir s))=f (A.dir s)-A.u s
    change f (opp (A.dir s))=f (A.dir s)-(A.dir s).val
    rw [←hf.1 (A.dir s)]; abel
  have hxy (s : ℝ) : x s-y s=A.u s := hf.1 (A.dir s)
  have hy : ContDiff ℝ 2 y := he ▸ hx.sub A.smooth
  have dy (s : ℝ) : deriv y s=deriv x s-deriv A.u s := by
    rw [he,deriv_sub (hx.differentiable (by decide) s) (A.smooth.differentiable (by decide) s)]
  have tang (s : ℝ) : ⟪A.u s, deriv y s⟫_ℝ=0 := by
    have H := tangent hf (u := fun s=>opp (A.dir s)) ((hy.differentiable (by decide) s).hasDerivAt)
    change ⟪-A.u s,deriv y s⟫_ℝ=0 at H
    simpa using H
  have tangent_deriv := ((A.smooth.differentiable (by decide) t).hasDerivAt.inner ℝ
    ((hy.differentiable_deriv_two t).hasDerivAt))
  have tang2 : ⟪A.u t,deriv (deriv y) t⟫_ℝ+⟪deriv A.u t,deriv y t⟫_ℝ=0 := by
    rw [show (fun s=>⟪A.u s,deriv y s⟫_ℝ)=(fun _=>0) by funext s; exact tang s] at tangent_deriv
    exact tangent_deriv.unique (hasDerivAt_const t (0:ℝ))
  change baseCross x y t 0=1 ∧ crossD1 x y t 0=0 ∧ crossD2 x y t 0= -2*gap A.u x t
  simp only [baseCross,crossD1,crossD2,add_zero,hxy,A.unit,one_pow,tang,mul_zero,and_self_left]
  constructor
  · trivial
  · have E : ⟪A.u t,deriv (deriv y) t⟫_ℝ= -⟪deriv A.u t,deriv y t⟫_ℝ := by linarith
    rw [E, dy, norm_sub_sq_real,inner_sub_right,real_inner_self_eq_norm_sq,gap,
      real_inner_comm (deriv A.u t) (deriv x t)]
    ring
end CW
