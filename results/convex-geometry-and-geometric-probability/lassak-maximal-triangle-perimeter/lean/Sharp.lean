import Means
import Mathlib.Tactic.FinCases

noncomputable section
open scoped BigOperators
namespace Lassak

def euclidLength (x:Vec 2):ℝ:=Real.sqrt (x 0^2+x 1^2)

def euclidGauge : Gauge 2 where
  length:=euclidLength
  length_zero:=by simp [euclidLength]
  length_pos:=by
    intro x hx
    apply Real.sqrt_pos.mpr
    by_contra! h
    have H0:x 0=0:=by nlinarith [sq_nonneg (x 1)]
    have H1:x 1=0:=by nlinarith [sq_nonneg (x 0)]
    apply hx
    funext i
    fin_cases i <;> assumption
  length_smul:=by
    intro t ht x
    unfold euclidLength
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [show (t*x 0)^2+(t*x 1)^2=t^2*(x 0^2+x 1^2) by ring,
      Real.sqrt_mul (sq_nonneg t),Real.sqrt_sq ht]

lemma euclid_ball_iff (x:Vec 2):euclidGauge.length x≤1 ↔ x 0^2+x 1^2≤1:=by
  change Real.sqrt (x 0^2+x 1^2)≤1 ↔ _
  rw [Real.sqrt_le_iff]
  norm_num

lemma det3 (v:Vertices 2):
    (hom v).det=
      (v 1 0-v 0 0)*(v 2 1-v 0 1)-(v 2 0-v 0 0)*(v 1 1-v 0 1):=by
  rw [Matrix.det_fin_three]
  change 1*v 1 0*v 2 1-1*v 1 1*v 2 0-v 0 0*1*v 2 1+
    v 0 0*v 1 1*1+v 0 1*1*v 2 0-v 0 1*v 1 0*1=_
  ring

/-- Exact elementary determinant inequality for every triple in the
Euclidean unit disk, including all interior, duplicate and degenerate cases. -/
theorem euclid_volume_upper (v:Vertices 2)(hv:∀ i,euclidGauge.length (v i)≤1):
    volumeDet v≤3*Real.sqrt 3/2:=by
  let x0:=v 0 0
  let x1:=v 1 0
  let x2:=v 2 0
  let y0:=v 0 1
  let y1:=v 1 1
  let y2:=v 2 1
  have h0:x0^2+y0^2≤1:=(euclid_ball_iff _).mp (hv 0)
  have h1:x1^2+y1^2≤1:=(euclid_ball_iff _).mp (hv 1)
  have h2:x2^2+y2^2≤1:=(euclid_ball_iff _).mp (hv 2)
  let A:=3*(x0^2+x1^2+x2^2)-(x0+x1+x2)^2
  let B:=3*(y0^2+y1^2+y2^2)-(y0+y1+y2)^2
  let C:=3*(x0*y0+x1*y1+x2*y2)-(x0+x1+x2)*(y0+y1+y2)
  have hA:0≤A:=by
    dsimp [A]
    nlinarith [sq_nonneg (x0-x1),sq_nonneg (x1-x2),sq_nonneg (x0-x2)]
  have hB:0≤B:=by
    dsimp [B]
    nlinarith [sq_nonneg (y0-y1),sq_nonneg (y1-y2),sq_nonneg (y0-y2)]
  have hAB:A+B≤9:=by
    dsimp [A,B]
    nlinarith [sq_nonneg (x0+x1+x2),sq_nonneg (y0+y1+y2)]
  have hprod:4*A*B≤81:=by
    calc
      _≤(A+B)^2:=by nlinarith [sq_nonneg (A-B)]
      _≤9^2:=pow_le_pow_left₀ (add_nonneg hA hB) hAB 2
      _=_:=by norm_num
  have hdet:3*(hom v).det^2=A*B-C^2:=by
    rw [det3]
    dsimp [A,B,C,x0,x1,x2,y0,y1,y2]
    ring
  have hd:(hom v).det^2≤27/4:=by nlinarith [sq_nonneg C]
  have hroot:(3*Real.sqrt 3/2)^2=27/4:=by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
  unfold volumeDet
  apply (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (by norm_num : (2:ℕ)≠0)).mp
  rw [sq_abs,hroot]
  exact hd

def point (x y:ℝ):Vec 2 := fun i=>if i=0 then x else y
@[simp] lemma point_zero (x y:ℝ):point x y 0=x:=by simp [point]
@[simp] lemma point_one (x y:ℝ):point x y 1=y:=by simp [point]

def regular:Vertices 2:=fun i=>
  if i=0 then point 1 0 else if i=1 then point (-1/2) (Real.sqrt 3/2)
  else point (-1/2) (-Real.sqrt 3/2)

lemma regular_mem (i:Fin 3):euclidGauge.length (regular i)≤1:=by
  apply (euclid_ball_iff _).mpr
  fin_cases i <;> simp [regular] <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]

lemma regular_volume:volumeDet regular=3*Real.sqrt 3/2:=by
  unfold volumeDet
  rw [det3]
  have hs:0≤Real.sqrt 3:=Real.sqrt_nonneg _
  simp [regular]
  rw [abs_of_nonneg (by nlinarith)]
  ring

theorem regular_maximal:Maximal euclidGauge regular:=by
  refine ⟨regular_mem,?_⟩
  intro w hw
  rw [regular_volume]
  exact euclid_volume_upper w hw

lemma regular_side (i:Fin 3):ell euclidGauge regular i=Real.sqrt 3:=by
  change Real.sqrt ((edge regular i 0)^2+(edge regular i 1)^2)=_
  congr 1
  fin_cases i
  · change (regular 0 0-regular 2 0)^2+(regular 0 1-regular 2 1)^2=3
    simp [regular]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
  · change (regular 1 0-regular 0 0)^2+(regular 1 1-regular 0 1)^2=3
    simp [regular]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
  · change (regular 2 0-regular 1 0)^2+(regular 2 1-regular 1 1)^2=3
    simp [regular]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]

lemma regular_perimeter:perimeter euclidGauge regular=3*Real.sqrt 3:=by
  unfold perimeter
  simp [regular_side,nsmul_eq_mul]

/-- Sharpness is an explicit attained example, no unproved assertion about
Euclidean extremizers. -/
theorem planar_sharp:∃ G:Gauge 2,∃ v:Vertices 2,Maximal G v ∧
    (∀ x,G.length x=euclidLength x) ∧ perimeter G v=3*Real.sqrt 3:=
  ⟨euclidGauge,regular,regular_maximal,fun _=>rfl,regular_perimeter⟩

#print axioms euclid_volume_upper
#print axioms planar_sharp
end Lassak
