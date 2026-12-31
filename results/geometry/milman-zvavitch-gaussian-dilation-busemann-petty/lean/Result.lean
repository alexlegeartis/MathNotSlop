import SectionComparison
import VolumeComparison
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace MZ
open Real MeasureTheory Set Filter Function Metric
open scoped ContDiff Topology InnerProductSpace Pointwise
noncomputable section

def dilation {n:ℕ} (r:ℝ) (K:Set (Vec n)) : Set (Vec n) :=
  (fun x:Vec n=>r•x) '' K

theorem axis_exists (N:ℕ) : Nonempty (Sphere (N+4)) := by
  let i:Fin (N+4):=⟨0,by omega⟩
  refine ⟨⟨EuclideanSpace.single i (1:ℝ),?_⟩⟩
  rw [Metric.mem_sphere,dist_zero_right,EuclideanSpace.norm_single]
  norm_num

/-- Literal radius form: smooth strongly convex symmetric bodies,
all positive common dilations, strict opposite ambient inequality,
and all radial truncations of the unweighted sections. -/
theorem milman_zvavitch_radial {N:ℕ} (hN:0<N) (p:PolarData N)
    (geo:GeometryInputs N) (φ:Density) :
    ∃ P Q:Radius (N+4), StrongRadial P ∧ StrongRadial Q ∧
      (∀ u:Sphere (N+4), ∀ r>0,
        sectionMass u φ.f (radialSet P r)≤sectionMass u φ.f (radialSet Q r)) ∧
      ambientMass φ.f (radialSet Q 1)<ambientMass φ.f (radialSet P 1) ∧
      (∀ u:Sphere (N+4), ∀ r>0, ∀ R≥0,
        sectionMass u (fun _=>1) (radialSet P r∩Metric.closedBall 0 R)≤
        sectionMass u (fun _=>1) (radialSet Q r∩Metric.closedBall 0 R)) := by
  obtain ⟨a⟩:=axis_exists N
  obtain ⟨b⟩:=perturbationPair_exists hN p geo a
  obtain ⟨t,ht,hrev⟩:=small_scale_reversal b φ
  let P:Radius (N+4):=fun v=>t*b.L v
  let Q:Radius (N+4):=fun v=>t*b.K v
  refine ⟨P,Q,geo.similarity b.L b.hL t ht,geo.similarity b.K b.hK t ht,?_,?_,?_⟩
  · intro u r hr
    change sectionMass u φ.f (radialSet (fun v=>t*b.L v) r)≤sectionMass u φ.f (radialSet (fun v=>t*b.K v) r)
    rw [radial_rescale,radial_rescale]
    exact b.section_order φ u (mul_pos hr ht)
  · change ambientMass φ.f (radialSet (fun v=>t*b.K v) 1)<ambientMass φ.f (radialSet (fun v=>t*b.L v) 1)
    rw [radial_rescale,radial_rescale,one_mul]
    exact hrev
  · intro u r hr R hR
    change sectionMass u _ (radialSet (fun v=>t*b.L v) r∩Metric.closedBall 0 R)≤
      sectionMass u _ (radialSet (fun v=>t*b.K v) r∩Metric.closedBall 0 R)
    rw [radial_rescale,radial_rescale]
    exact b.trunc_order u (mul_pos hr ht) hR

/-- The actual set-theoretic conclusion, not merely angular integrals. -/
def Counterexample (n:ℕ) (f:ℝ→ℝ) : Prop :=
  ∃ P Q:Set (Vec n), Body P ∧ Body Q ∧ SmoothBoundary P ∧ SmoothBoundary Q ∧
    (∀ u:Sphere n, ∀ r>0, sectionMass u f (dilation r P)≤sectionMass u f (dilation r Q)) ∧
    ambientMass f Q<ambientMass f P ∧
    (∀ u:Sphere n, ∀ r>0, ∀ R≥0,
      sectionMass u (fun _=>1) (dilation r P∩Metric.closedBall 0 R)≤
      sectionMass u (fun _=>1) (dilation r Q∩Metric.closedBall 0 R))

theorem milman_zvavitch_sets {N:ℕ} (hN:0<N) (p:PolarData N)
    (geo:GeometryInputs N) (φ:Density) : Counterexample (N+4) φ.f := by
  obtain ⟨P,Q,hP,hQ,hsec,hrev,htrunc⟩:=milman_zvavitch_radial hN p geo φ
  refine ⟨radialSet P 1,radialSet Q 1,hP.body,hQ.body,hP.curvature,hQ.curvature,?_,hrev,?_⟩
  · intro u r hr
    unfold dilation
    rw [←radial_dilate P hr,←radial_dilate Q hr]
    exact hsec u r hr
  · intro u r hr R hR
    unfold dilation
    rw [←radial_dilate P hr,←radial_dilate Q hr]
    exact htrunc u r hr R hR

theorem dimension_coverage {n:ℕ} (hn:5≤n) : ∃ N:ℕ,0<N ∧ n=N+4 :=
  ⟨n-4,by omega,by omega⟩

theorem milman_zvavitch_all_dimensions
    (p:∀ N:ℕ,0<N→Nonempty (PolarData N))
    (geo:∀ N:ℕ,0<N→GeometryInputs N) {n:ℕ} (hn:5≤n) (φ:Density) :
    Counterexample n φ.f := by
  obtain ⟨N,hN,rfl⟩:=dimension_coverage hn
  obtain ⟨pd⟩:=p N hN
  exact milman_zvavitch_sets hN pd (geo N hN) φ

/-- Literal domain [0,∞): extension by the value at zero is continuous
and does not change any density integral at norms. -/
abbrev Ray := Set.Ici (0:ℝ)
def rayExtend (φ:Ray→ℝ) (t:ℝ) : ℝ := φ ⟨max t 0,show 0≤max t 0 from le_max_right t 0⟩

theorem rayExtend_cont {φ:Ray→ℝ} (hc:Continuous φ) : Continuous (rayExtend φ) :=
  by
    change Continuous (φ ∘ (fun t:ℝ=> (⟨max t 0,show 0≤max t 0 from le_max_right t 0⟩ : Ray)))
    exact hc.comp ((continuous_id.max continuous_const).subtype_mk _)

theorem rayExtend_of_nonneg (φ:Ray→ℝ) {t:ℝ} (h:0≤t) : rayExtend φ t=φ ⟨t,h⟩ := by
  unfold rayExtend
  congr 1
  exact Subtype.ext (max_eq_left h)

def rayDensity (φ:Ray→ℝ) (hc:Continuous φ) (hp:∀x,0<φ x) (hm:Antitone φ) : Density where
  f:=rayExtend φ
  cont:=rayExtend_cont hc
  pos:=fun t ht=>by rw [rayExtend_of_nonneg φ ht]; exact hp _
  anti:=by
    intro x hx y hy hxy
    rw [rayExtend_of_nonneg φ hx,rayExtend_of_nonneg φ hy]
    exact hm hxy

theorem milman_zvavitch_onRay
    (p:∀ N:ℕ,0<N→Nonempty (PolarData N))
    (geo:∀ N:ℕ,0<N→GeometryInputs N) {n:ℕ} (hn:5≤n)
    (φ:Ray→ℝ) (hc:Continuous φ) (hp:∀x,0<φ x) (hm:Antitone φ) :
    Counterexample n (rayExtend φ) :=
  milman_zvavitch_all_dimensions p geo hn (rayDensity φ hc hp hm)

/-- The literal inherited Euclidean hyperplane has dimension n−1. -/
theorem hyper_dimension {n:ℕ} (u:Sphere n) : Module.finrank ℝ (Hyper u)=n-1 := by
  let f:Vec n→ₗ[ℝ]ℝ:=(innerSL ℝ (u:Vec n)).toLinearMap
  have he:∀ x,f x=⟪(u:Vec n),x⟫_ℝ:=fun _=>rfl
  have hs:Function.Surjective f:=by
    intro y
    refine ⟨y•(u:Vec n),?_⟩
    rw [he,real_inner_smul_right,real_inner_self_eq_norm_sq,norm_sphere,one_pow,mul_one]
  have hr:LinearMap.range f=⊤:=LinearMap.range_eq_top.mpr hs
  have hf:=LinearMap.finrank_range_add_finrank_ker f
  rw [hr,finrank_top,Module.finrank_self,finrank_euclideanSpace_fin] at hf
  change Module.finrank ℝ (LinearMap.ker f)=n-1
  omega

def gauss (t:ℝ) : ℝ := Real.exp (-t^2/2)

def gaussDensity : Density where
  f:=gauss
  cont:=by unfold gauss; fun_prop
  pos:=fun _ _=>Real.exp_pos _
  anti:=by
    intro x hx y hy hxy
    unfold gauss
    apply Real.exp_le_exp.mpr
    change 0≤x at hx
    change 0≤y at hy
    nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (add_nonneg hx hy)]

/-- The exponent is minus a convex function of the Euclidean vector,
so this is precisely a positive rotation-invariant log-concave density. -/
theorem gaussian_potential_convex (n:ℕ) :
    ConvexOn ℝ univ (fun x:Vec n=>‖x‖^2/2) := by
  refine ⟨convex_univ,?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  have hn:‖a•x+b•y‖≤a*‖x‖+b*‖y‖:=by
    calc
      _≤‖a•x‖+‖b•y‖:=norm_add_le _ _
      _=_:=by rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb]
  have hp:=pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hJ:(a*‖x‖+b*‖y‖)^2≤a*‖x‖^2+b*‖y‖^2:=by
    have he:a*‖x‖^2+b*‖y‖^2-(a*‖x‖+b*‖y‖)^2=a*b*(‖x‖-‖y‖)^2:=by
      linear_combination -(a*‖x‖^2+b*‖y‖^2)*hab
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x‖-‖y‖))]
  linarith

end
end MZ
