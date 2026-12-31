import Gaussian
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace MZ
open Real MeasureTheory Set Filter Function Metric
open scoped ContDiff Topology InnerProductSpace Pointwise
noncomputable section

/-- All 1D central hyperplanes are the zero space; their section
masses are independent of any origin-containing interval. -/
theorem one_dim_sections {u:Sphere 1} {K L:Set (Vec 1)} (hK:0∈K) (hL:0∈L) :
    gaussianSection u K=gaussianSection u L := by
  have hz:Module.finrank ℝ (Hyper u)=0:=by rw [hyper_dimension]
  have hsub:Subsingleton (Hyper u):=Module.finrank_zero_iff.mp hz
  have he:∀x:Hyper u,(x:Vec 1)=0:=fun x=>congrArg Subtype.val (hsub.elim x 0)
  have eK:{x:Hyper u | (x:Vec 1)∈K}=univ:=by
    ext x; simp [he x,hK]
  have eL:{x:Hyper u | (x:Vec 1)∈L}=univ:=by
    ext x; simp [he x,hL]
  unfold gaussianSection sectionMass
  rw [eK,eL]

theorem ball_body {n:ℕ} {r:ℝ} (hr:0<r) : Body (Metric.closedBall (0:Vec n) r) := by
  refine ⟨isCompact_closedBall _ _,convex_closedBall _ _,?_,?_⟩
  · have hh:(0:Vec n)∈Metric.ball 0 r:=Metric.mem_ball_self hr
    exact interior_mono ball_subset_closedBall (by simpa only [isOpen_ball.interior_eq] using hh : (0:Vec n)∈interior (Metric.ball 0 r))
  · intro x hx
    simpa [Metric.mem_closedBall,dist_zero_right,norm_neg] using hx

theorem gauss_ball_strict_one :
    gaussianMass (Metric.closedBall (0:Vec 1) 1)<gaussianMass (Metric.closedBall (0:Vec 1) 2) := by
  let K:=Metric.closedBall (0:Vec 1) 2
  let L:=Metric.closedBall (0:Vec 1) 1
  let f:Vec 1→ℝ:=fun x=>gauss ‖x‖
  have hLK:L⊆K:=closedBall_subset_closedBall (by norm_num)
  have hD:MeasurableSet (K\L):=measurableSet_closedBall.diff measurableSet_closedBall
  have hK:MeasurableSet K:=measurableSet_closedBall
  have hL:MeasurableSet L:=measurableSet_closedBall
  have hf:Continuous f:=gaussDensity.cont.comp continuous_norm
  have iK:IntegrableOn f K:=hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have iL:IntegrableOn f L:=iK.mono_set hLK
  have iD:IntegrableOn f (K\L):=iK.mono_set diff_subset
  have hfp:∀x,0<f x:=fun _=>Real.exp_pos _
  let a:Vec 1:=EuclideanSpace.single (0:Fin 1) (3/2:ℝ)
  have ha:‖a‖=3/2:=by dsimp [a]; rw [EuclideanSpace.norm_single]; norm_num
  have hball:Metric.ball a (1/4)⊆K\L:=by
    intro x hx
    have hh:‖x-a‖<1/4:=by simpa [Metric.mem_ball,dist_eq_norm] using hx
    have hupper:‖x‖≤‖x-a‖+‖a‖:=by
      simpa only [sub_add_cancel] using norm_add_le (x-a) a
    have hlower:‖a‖≤‖x-a‖+‖x‖:=by
      have hh':=norm_sub_le x (x-a)
      rw [sub_sub_cancel] at hh'
      linarith
    refine ⟨?_,?_⟩
    · change dist x 0≤2
      rw [dist_zero_right]
      linarith
    · change ¬dist x 0≤1
      rw [dist_zero_right]
      linarith
  have hDpos:0<volume (K\L):=(measure_ball_pos volume a (by norm_num : (0:ℝ)<1/4)).trans_le (measure_mono hball)
  have hsupport:Function.support f=univ:=by ext x; simp [(hfp x).ne']
  have hpos:0<∫ x in K\L,f x:=by
    apply (setIntegral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall (fun x=>(hfp x).le)) iD).2
    simpa [hsupport] using hDpos
  have hdisj:Disjoint L (K\L):=disjoint_sdiff_right
  have hu:L∪(K\L)=K:=union_sdiff_cancel hLK
  have he:=setIntegral_union hdisj hD iL iD
  rw [hu] at he
  unfold gaussianMass ambientMass
  change gaussianFactor 1*(∫ x in L,f x)<gaussianFactor 1*(∫ x in K,f x)
  exact mul_lt_mul_of_pos_left (by linarith) (gaussianFactor_pos 1)

/-- Boundary clarification: the conventional Busemann–Petty range is
n≥2. The literal expression in dimension 1 has a trivial obstruction. -/
theorem gaussian_one_fails : ¬GaussianDilation 1 := by
  intro h
  let K:=Metric.closedBall (0:Vec 1) 2
  let L:=Metric.closedBall (0:Vec 1) 1
  have hK:Body K:=ball_body (by norm_num)
  have hL:Body L:=ball_body (by norm_num)
  have hd:∀u:Sphere 1,∀r>0,gaussianSection u (dilation r K)≤gaussianSection u (dilation r L):=by
    intro u r hr
    apply le_of_eq (one_dim_sections (u:=u) (K:=dilation r K) (L:=dilation r L) ?_ ?_)
    · exact ⟨0,interior_subset hK.origin,by simp⟩
    · exact ⟨0,interior_subset hL.origin,by simp⟩
  exact not_le_of_gt gauss_ball_strict_one (h K L hK hL hd)


/-- If the literal expression is considered for every positive
dimension, the exact affirmative range is 2 through 4. -/
theorem gaussian_positive_dimension_exact
    (p:∀ N:ℕ,0<N→Nonempty (PolarData N))
    (geo:∀ N:ℕ,0<N→GeometryInputs N) (prior:GaussianOrdinary)
    {n:ℕ} (hn:1≤n) : GaussianDilation n ↔ 2≤n ∧ n≤4 := by
  by_cases h:2≤n
  · rw [gaussian_dilation_exact p geo prior h]
    simp [h]
  · have he:n=1:=by omega
    subst n
    constructor
    · intro hd; exact False.elim (gaussian_one_fails hd)
    · omega

/-- Literal half-line density integrals; the extension is irrelevant
on norms, including in the inherited hyperplane norm. -/
theorem ambient_ray_exact {n:ℕ} (φ:Ray→ℝ) (K:Set (Vec n)) :
    ambientMass (rayExtend φ) K=∫ x in K,φ ⟨‖x‖,norm_nonneg x⟩ := by
  unfold ambientMass
  simp_rw [rayExtend_of_nonneg φ (norm_nonneg _)]

theorem section_ray_exact {n:ℕ} (φ:Ray→ℝ) (u:Sphere n) (K:Set (Vec n)) :
    sectionMass u (rayExtend φ) K=
      ∫ x : Hyper u in {y:Hyper u|(y:Vec n)∈K},φ ⟨‖x‖,norm_nonneg x⟩ := by
  unfold sectionMass
  simp_rw [rayExtend_of_nonneg φ (norm_nonneg _)]

end
end MZ
