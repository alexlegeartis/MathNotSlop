import Boundary
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Normed.Module.RCLike.Real
open Set Metric
open scoped RealInnerProductSpace
namespace SOJ
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem ball_body (a : E) {r : ℝ} (hr : 0<r) : Body (closedBall a r) :=
  ⟨isCompact_closedBall _ _,convex_closedBall _ _,⟨a,ball_subset_interior_closedBall (mem_ball_self hr)⟩⟩

theorem ball_reflect (a : E) (r : ℝ) : reflect 0 (closedBall a r) = closedBall (-a) r := by
  ext x
  change dist (0+0-x) a ≤ r ↔ dist x (-a) ≤ r
  simp only [zero_add,zero_sub,dist_eq_norm,sub_neg_eq_add]
  rw [show -x-a=-(x+a) by abel,norm_neg]

theorem sphere_reflect (a : E) (r : ℝ) : reflect 0 (sphere a r) = sphere (-a) r := by
  ext x
  change dist (0+0-x) a = r ↔ dist x (-a) = r
  simp only [zero_add,zero_sub,dist_eq_norm,sub_neg_eq_add]
  rw [show -x-a=-(x+a) by abel,norm_neg]

theorem origin_in_ball (a : E) {r : ℝ} (ha : ‖a‖<r) : (0:E)∈interior (closedBall a r) :=
  ball_subset_interior_closedBall (by simpa [mem_ball,dist_eq_norm] using ha)

/-- Both signs at the origin determine a centrally symmetric body uniquely. -/
theorem symmetric_unique {K : Set E} (hK : Body K) (hp : (0:E)∈interior K) (hs : reflect 0 K = K) :
    ∃! M, RadialRealizes (fun _ : Unit =>(0:E)) (fun _ : Unit =>(0:E)) K M := by
  have hb (M : Set E) := source_bridge (fun _ : Unit =>(0:E)) (fun _ : Unit =>(0:E)) (M:=M) hK (fun _=>hp) (fun _=>hp)
  refine ⟨K,⟨hK,fun _=>⟨hp,fun _ _=>rfl⟩,fun _=>⟨hp,fun _ _=>rfl⟩⟩,?_⟩
  intro M hM
  have ⟨hM,hu,hi⟩ := (hb M).mpr hM
  have hU := (hu ()).2
  have hI := (hi ()).2
  change M∪reflect 0 M = K∪reflect 0 K at hU
  change M∩reflect 0 M = K∩reflect 0 K at hI
  rw [hs,union_self] at hU
  rw [hs,inter_self] at hI
  exact Subset.antisymm (hU ▸ subset_union_left) (hI ▸ inter_subset_left)

/-- Centered balls refute necessity of the literal strict-density condition. -/
theorem centered_counterexample [Nontrivial E] {r : ℝ} (hr : 0<r) :
    let K := closedBall (0:E) r
    StrictConvex ℝ K ∧ (0:E) ∈ interior K ∧
      (∃! M, RadialRealizes (fun _ : Unit =>(0:E)) (fun _ : Unit =>(0:E)) K M) ∧
      closure (strictNear K 0 ∪ strictFar K 0) ≠ frontier K := by
  dsimp
  have hb := ball_body (0:E) hr
  have hp := origin_in_ball (0:E) (by simpa using hr)
  have he : reflect (0:E) (closedBall 0 r) = closedBall 0 r := by simpa using ball_reflect (0:E) r
  refine ⟨strictConvex_closedBall ℝ _ _,hp,symmetric_unique hb hp he,?_⟩
  rw [strict_union hb hp,frontier_closedBall _ hr.ne',sphere_reflect,neg_zero,sdiff_self,closure_empty]
  have hne : (sphere (0:E) r).Nonempty := NormedSpace.sphere_nonempty.mpr hr.le
  exact (Nonempty.ne_empty hne).symm

/-- On one sphere, membership in the reflected sphere means exact
orthogonality to the nonzero center. -/
theorem sphere_equator {a x : E} {r : ℝ} (hr : 0≤r) (hx : x∈sphere a r) :
    x∈reflect 0 (sphere a r) ↔ ⟪x,a⟫=0 := by
  rw [sphere_reflect]
  rw [mem_sphere,dist_eq_norm,sub_neg_eq_add]
  have hsub : ‖x-a‖=r := by simpa [mem_sphere,dist_eq_norm] using hx
  have h1 := norm_add_sq_real x a
  have h2 := norm_sub_sq_real x a
  rw [hsub] at h2
  constructor
  · intro hh
    rw [hh] at h1
    linarith
  · intro hh
    have hsq : ‖x+a‖^2=r^2 := by linarith
    nlinarith [norm_nonneg (x+a)]

/-- The non-equatorial part is dense in the sphere when 0<‖a‖<r.
A point in the equator is approached by a continuous explicit meridian. -/
theorem sphere_off_equator_dense {a : E} {r : ℝ} (ha : 0<‖a‖) (har : ‖a‖<r) :
    closure (sphere a r \ reflect 0 (sphere a r)) = sphere a r := by
  refine Subset.antisymm (closure_minimal sdiff_subset isClosed_sphere) ?_
  intro x hx
  by_cases hn : x∈reflect 0 (sphere a r)
  · have horth : ⟪x,a⟫=0 := (sphere_equator (by linarith) hx).mp hn
    have hortha : ⟪a,x⟫=0 := by rwa [real_inner_comm]
    have hxn : ‖x‖^2=r^2-‖a‖^2 := by
      have hh := norm_sub_sq_real x a
      have hx' : ‖x-a‖=r := by simpa [mem_sphere,dist_eq_norm] using hx
      rw [hx',horth] at hh
      linarith
    have hxpos : 0<‖x‖ := by
      nlinarith [norm_nonneg x]
    let f : ℝ→ℝ := fun t => Real.sqrt ((r^2-(t-1)^2*‖a‖^2)/‖x‖^2)
    let z : ℝ→E := fun t => t • a+f t • x
    have hf0 : f 0=1 := by
      dsimp [f]
      norm_num
      rw [← hxn,Real.sqrt_sq hxpos.le,div_self hxpos.ne']
    have hz0 : z 0=x := by simp [z,hf0]
    have hzc : Continuous z := by dsimp [z,f]; fun_prop
    have hzS (t : ℝ) (ht : 0<t) (ht1 : t<1) : z t ∈ sphere a r \ reflect 0 (sphere a r) := by
      have hsquare : (t-1)^2≤1 := by nlinarith
      have hnum : 0≤r^2-(t-1)^2*‖a‖^2 := by
        have := mul_le_mul_of_nonneg_right hsquare (sq_nonneg ‖a‖)
        nlinarith
      have hf2 : (f t)^2*‖x‖^2 = r^2-(t-1)^2*‖a‖^2 := by
        dsimp [f]
        rw [Real.sq_sqrt (div_nonneg hnum (sq_nonneg ‖x‖))]
        field_simp
      have hza : z t-a=(t-1) • a+f t • x := by dsimp [z]; module
      have hsq : ‖z t-a‖^2=r^2 := by
        rw [hza,norm_add_sq_real,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
          real_inner_smul_left,real_inner_smul_right,hortha]
        rw [mul_pow,mul_pow,sq_abs,sq_abs]
        linarith
      have hzs : z t∈sphere a r := by
        rw [mem_sphere,dist_eq_norm]
        nlinarith [norm_nonneg (z t-a)]
      have hdot : 0<⟪z t,a⟫ := by
        dsimp [z]
        rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq,horth,mul_zero,add_zero]
        positivity
      exact ⟨hzs,fun h => hdot.ne' ((sphere_equator (by linarith) hzs).mp h)⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨δ,hδ,hcont⟩ := Metric.continuousAt_iff.mp hzc.continuousAt ε hε
    let t := min (δ/2) (1/2:ℝ)
    have ht : 0<t := lt_min (by linarith) (by norm_num)
    have htδ : t<δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have ht1 : t<1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    refine ⟨z t,hzS t ht ht1,?_⟩
    have hdist : dist t 0 < δ := by rw [Real.dist_eq,sub_zero,abs_of_pos ht]; exact htδ
    have hh := hcont hdist
    rw [hz0] at hh
    simpa [dist_comm] using hh
  · exact subset_closure ⟨hx,hn⟩

theorem balls_distinct {a : E} {r : ℝ} (ha : 0<‖a‖) (hr : 0<r) :
    closedBall a r ≠ closedBall (-a) r := by
  let x := a+(r/‖a‖) • a
  have h1 : ‖x-a‖=r := by
    dsimp [x]
    rw [show a+(r/‖a‖) • a-a=(r/‖a‖) • a by abel,
      norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hr ha),div_mul_cancel₀ _ ha.ne']
  have h2 : ‖x-(-a)‖=2*‖a‖+r := by
    dsimp [x]
    rw [show a+(r/‖a‖) • a-(-a)=(2+r/‖a‖) • a by module,
      norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    field_simp
  intro he
  have hx : x∈closedBall a r := by
    rw [mem_closedBall,dist_eq_norm]
    rw [h1]
  rw [he] at hx
  rw [mem_closedBall,dist_eq_norm] at hx
  rw [h2] at hx
  linarith

/-- Translating the ball away from 0 refutes sufficiency of the strict-density
condition, in every dimension where such an a exists. -/
theorem offcenter_counterexample {a : E} {r : ℝ} (ha : 0<‖a‖) (har : ‖a‖<r) :
    let K := closedBall a r
    StrictConvex ℝ K ∧ (0:E) ∈ interior K ∧
      (¬∃! M, RadialRealizes (fun _ : Unit =>(0:E)) (fun _ : Unit =>(0:E)) K M) ∧
      closure (strictNear K 0 ∪ strictFar K 0) = frontier K := by
  let K := closedBall a r
  let M := closedBall (-a) r
  have hr : 0<r := lt_trans ha har
  have hK := ball_body a hr
  have hM := ball_body (-a) hr
  have hpK := origin_in_ball a har
  have hpM := origin_in_ball (-a) (by simpa using har)
  have he : reflect 0 K=M := ball_reflect a r
  have he' : reflect 0 M=K := by rw [← he,reflect_invol]
  have hn : K≠M := balls_distinct ha hr
  have hRadK : RadialRealizes (fun _ : Unit =>(0:E)) (fun _ : Unit =>(0:E)) K K :=
    ⟨hK,fun _=>⟨hpK,fun _ _=>rfl⟩,fun _=>⟨hpK,fun _ _=>rfl⟩⟩
  have hRM : Realizes (measured (fun _ : Unit =>(0:E)) (fun _ : Unit =>(0:E)) K) M := by
    refine ⟨hM,fun _=>⟨hpM,?_⟩,fun _=>⟨hpM,?_⟩⟩
    · change M∪reflect 0 M=K∪reflect 0 K
      rw [he,he',union_comm]
    · change M∩reflect 0 M=K∩reflect 0 K
      rw [he,he',inter_comm]
  have hRadM := (source_bridge (fun _ : Unit =>(0:E)) (fun _ : Unit =>(0:E)) hK (fun _=>hpK) (fun _=>hpK)).mp hRM
  refine ⟨strictConvex_closedBall ℝ a r,hpK,?_,?_⟩
  · rintro ⟨N,hN,hu⟩
    exact hn ((hu K hRadK).trans (hu M hRadM).symm)
  · rw [strict_union hK hpK]
    change closure (frontier (closedBall a r) \ reflect 0 (frontier (closedBall a r))) = _
    rw [frontier_closedBall a hr.ne']
    exact sphere_off_equator_dense ha har

end SOJ
