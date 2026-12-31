import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

namespace EMS
open scoped RealInnerProductSpace
abbrev E (ι : Type*) [Fintype ι] := EuclideanSpace ℝ ι

structure Axes (ι : Type*) where
  i0 : ι
  i1 : ι
  i2 : ι
  i3 : ι
  h01 : i0≠i1
  h02 : i0≠i2
  h03 : i0≠i3
  h12 : i1≠i2
  h13 : i1≠i3
  h23 : i2≠i3

namespace Axes
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Axes ι)

noncomputable def v (a b c d : ℝ) : E ι :=
  EuclideanSpace.single A.i0 a + EuclideanSpace.single A.i1 b +
  EuclideanSpace.single A.i2 c + EuclideanSpace.single A.i3 d

@[simp] lemma v0 (a b c d : ℝ) : A.v a b c d A.i0=a := by
  simp [v,PiLp.single_apply,A.h01,A.h02,A.h03]
@[simp] lemma v1 (a b c d : ℝ) : A.v a b c d A.i1=b := by
  simp [v,PiLp.single_apply,A.h01.symm,A.h12,A.h13]
@[simp] lemma v2 (a b c d : ℝ) : A.v a b c d A.i2=c := by
  simp [v,PiLp.single_apply,A.h02.symm,A.h12.symm,A.h23]
@[simp] lemma v3 (a b c d : ℝ) : A.v a b c d A.i3=d := by
  simp [v,PiLp.single_apply,A.h03.symm,A.h13.symm,A.h23.symm]

lemma v_sub (a b c d a' b' c' d' : ℝ) :
    A.v a b c d-A.v a' b' c' d'=A.v (a-a') (b-b') (c-c') (d-d') := by
  ext j
  simp [v,PiLp.single_apply]
  split_ifs <;> ring
lemma v_add (a b c d a' b' c' d' : ℝ) :
    A.v a b c d+A.v a' b' c' d'=A.v (a+a') (b+b') (c+c') (d+d') := by
  ext j
  simp [v,PiLp.single_apply]
  split_ifs <;> ring
lemma v_norm_sq (a b c d : ℝ) : ‖A.v a b c d‖^2=a^2+b^2+c^2+d^2 := by
  rw [←real_inner_self_eq_norm_sq]
  -- Expand only the first copy of v, and use the exact coordinate values of the second.
  conv_lhs => lhs; rw [v]
  simp only [inner_add_left,EuclideanSpace.inner_single_left, RCLike.conj_to_real,v0,v1,v2,v3]
  ring
lemma v_dist_sq (a b c d a' b' c' d' : ℝ) :
    dist (A.v a b c d) (A.v a' b' c' d')^2=(a-a')^2+(b-b')^2+(c-c')^2+(d-d')^2 := by
  rw [dist_eq_norm,A.v_sub,A.v_norm_sq]

noncomputable def p (t : ℝ) : E ι := A.v 0 0 t 0
noncomputable def q (x : ℝ) : E ι := A.v x 1 0 0
@[simp] lemma p3 (t : ℝ) : A.p t A.i3=0 := by simp [p]
@[simp] lemma q3 (x : ℝ) : A.q x A.i3=0 := by simp [q]
lemma p_injective : Function.Injective A.p := by
  intro t s h
  have hh := congrArg (fun z : E ι=>z A.i2) h
  simpa [p] using hh
lemma q_injective : Function.Injective A.q := by
  intro t s h
  have hh := congrArg (fun z : E ι=>z A.i0) h
  simpa [q] using hh
lemma p_ne_q (t x : ℝ) : A.p t≠A.q x := by
  intro h
  have hh := congrArg (fun z : E ι=>z A.i1) h
  simp [p,q] at hh
lemma p_dist (t s : ℝ) : dist (A.p t) (A.p s)=dist t s := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [p,p,A.v_dist_sq,Real.dist_eq]
  simp
lemma q_dist (t s : ℝ) : dist (A.q t) (A.q s)=dist t s := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [q,q,A.v_dist_sq,Real.dist_eq]
  simp
lemma p_cont : Continuous A.p := (Isometry.of_dist_eq A.p_dist).continuous
lemma q_cont : Continuous A.q := (Isometry.of_dist_eq A.q_dist).continuous

noncomputable def V (t u r : ℝ) : ℝ := (1+r^2-u^2+t^2)/2
noncomputable def H (t u r : ℝ) : ℝ := Real.sqrt (1-u^2-(V t u r)^2)
noncomputable def center (t u r : ℝ) : E ι := A.v u (V t u r) t (H t u r)

lemma center_params {t u r : ℝ} (ht : |t|≤1/8) (hu : |u|≤1/8) (hr : |r|≤1/8) :
    0<1-u^2-(V t u r)^2 := by
  have hts : t^2≤(1/8:ℝ)^2 := (sq_le_sq).mpr (by simpa using ht)
  have hus : u^2≤(1/8:ℝ)^2 := (sq_le_sq).mpr (by simpa using hu)
  have hrs : r^2≤(1/8:ℝ)^2 := (sq_le_sq).mpr (by simpa using hr)
  have hV0 : 0≤V t u r := by unfold V; nlinarith [sq_nonneg t,sq_nonneg r]
  have hV1 : V t u r≤33/64 := by unfold V; nlinarith [sq_nonneg u]
  have hVs : (V t u r)^2≤(33/64:ℝ)^2 := (sq_le_sq₀ hV0 (by norm_num)).mpr hV1
  nlinarith
lemma center_p_sq {t u r : ℝ} (ht : |t|≤1/8) (hu : |u|≤1/8) (hr : |r|≤1/8) (s : ℝ) :
    dist (A.center t u r) (A.p s)^2=1+(t-s)^2 := by
  rw [center,p,A.v_dist_sq]
  have hs := Real.sq_sqrt (center_params ht hu hr).le
  change (H t u r)^2=1-u^2-(V t u r)^2 at hs
  nlinarith
lemma center_q_sq {t u r : ℝ} (ht : |t|≤1/8) (hu : |u|≤1/8) (hr : |r|≤1/8) (x : ℝ) :
    dist (A.center t u r) (A.q x)^2=1-r^2+(x-u)^2 := by
  rw [center,q,A.v_dist_sq]
  have hs := Real.sq_sqrt (center_params ht hu hr).le
  change (H t u r)^2=1-u^2-(V t u r)^2 at hs
  unfold V at hs ⊢
  nlinarith [hs]

/-- Exact intersection of the unit ball with the lower line. -/
theorem lower_trace {t u r : ℝ} (ht : |t|≤1/8) (hu : |u|≤1/8) (hr : |r|≤1/8) (s : ℝ) :
    A.p s∈Metric.closedBall (A.center t u r) 1 ↔ s=t := by
  rw [Metric.mem_closedBall,dist_comm (A.p s),←sq_le_sq₀ dist_nonneg (by norm_num),A.center_p_sq ht hu hr s]
  constructor <;> intro h <;> nlinarith [sq_nonneg (t-s)]

theorem upper_trace {t u r : ℝ} (ht : |t|≤1/8) (hu : |u|≤1/8) (hr : |r|≤1/8) (hr0 : 0≤r) (x : ℝ) :
    A.q x∈Metric.closedBall (A.center t u r) 1 ↔ |x-u|≤r := by
  rw [Metric.mem_closedBall,dist_comm (A.q x)]
  have hh := A.center_q_sq ht hu hr x
  rw [←sq_le_sq₀ dist_nonneg (by norm_num),hh]
  have he : |x-u|^2=(x-u)^2 := sq_abs _
  rw [←he]
  have h := sq_le_sq₀ (abs_nonneg (x-u)) hr0
  constructor <;> intro hx <;> (first | exact h.mp (by nlinarith) | have := h.mpr hx; nlinarith)

end Axes
end EMS
