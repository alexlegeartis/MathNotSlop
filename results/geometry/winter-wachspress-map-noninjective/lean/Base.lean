import ProductVolume

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace WinterW

def dot3Lin (v:V3):V3→ₗ[ℝ]ℝ where
  toFun u:=dot3 v u
  map_add' u w:=by
    rcases v with ⟨a,b,c⟩;rcases u with ⟨d,e,f⟩;rcases w with ⟨g,h,i⟩
    simp [dot3];ring
  map_smul' r u:=by
    rcases v with ⟨a,b,c⟩;rcases u with ⟨d,e,f⟩
    simp [dot3];ring

@[simp] lemma dot3Lin_apply (v u:V3):dot3Lin v u=dot3 v u:=rfl

lemma dot3_cont (v:V3):Continuous (dot3Lin v):=by
  change Continuous (fun u:V3=>v.1*u.1+v.2.1*u.2.1+v.2.2*u.2.2)
  exact ((continuous_const.mul continuous_fst).add
    (continuous_const.mul (continuous_fst.comp continuous_snd))).add
    (continuous_const.mul (continuous_snd.comp continuous_snd))

lemma dot3_add_left (u v w:V3):dot3 (u+v) w=dot3 u w+dot3 v w:=by
  rcases u with ⟨a,b,c⟩;rcases v with ⟨d,e,f⟩;rcases w with ⟨g,h,i⟩
  simp [dot3];ring
lemma dot3_smul_left (u w:V3)(r:ℝ):dot3 (r•u) w=r*dot3 u w:=by
  rcases u with ⟨a,b,c⟩;rcases w with ⟨d,e,f⟩
  simp [dot3];ring
lemma dot3_sub_left (u v w:V3):dot3 (u-v) w=dot3 u w-dot3 v w:=by
  rcases u with ⟨a,b,c⟩;rcases v with ⟨d,e,f⟩;rcases w with ⟨g,h,i⟩
  simp [dot3];ring

/-- This establishes that the six halfspace inequalities really define
the polar of the translated convex hull, not a surrogate polyhedron. -/
theorem polar_convexHull (x u:V3):u∈polar3 x↔∀ v∈P,dot3 (v-x) u≤1:=by
  constructor
  · intro h
    let H:Set V3:={v | dot3 (v-x) u≤1}
    have hconv:Convex ℝ H:=by
      intro v hv w hw a b ha hb hab
      change dot3 (a•v+b•w-x) u≤1
      change dot3 (v-x) u≤1 at hv
      change dot3 (w-x) u≤1 at hw
      rw [dot3_sub_left,dot3_add_left,dot3_smul_left,dot3_smul_left]
      rw [dot3_sub_left] at hv hw
      have h1:=mul_le_mul_of_nonneg_left hv ha
      have h2:=mul_le_mul_of_nonneg_left hw hb
      have hab':=congrArg (fun r:ℝ=>r*dot3 x u) hab
      nlinarith [hab']
    have hverts:range p⊆H:=by
      rintro v ⟨i,rfl⟩
      exact h i
    exact fun v hv=>convexHull_min hverts hconv hv
  · intro h i
    exact h (p i) (p_mem i)

def baseEval (y:ℝ)(i:Lab):V3→ₗ[ℝ]ℝ:=dot3Lin (p i-axis y)

lemma base_eval_cont (y:ℝ)(i:Lab):Continuous (baseEval y i):=dot3_cont _

theorem base_good {y:ℝ}(hy:y∈Ioo (-hi) hi):GoodEval (baseEval y):=by
  rintro ⟨x,t,z⟩ hu
  by_contra hn
  push_neg at hn
  have H0:=hn 0;have H1:=hn 1;have H2:=hn 2
  have H3:=hn 3;have H4:=hn 4;have H5:=hn 5
  change dot3 (p 0-axis y) (x,t,z)≤0 at H0
  change dot3 (p 1-axis y) (x,t,z)≤0 at H1
  change dot3 (p 2-axis y) (x,t,z)≤0 at H2
  change dot3 (p 3-axis y) (x,t,z)≤0 at H3
  change dot3 (p 4-axis y) (x,t,z)≤0 at H4
  change dot3 (p 5-axis y) (x,t,z)≤0 at H5
  rw [dp0] at H0;rw [dp1] at H1;rw [dp2] at H2
  rw [dp3] at H3;rw [dp4] at H4;rw [dp5] at H5
  have hp:0<hi-y:=by linarith [hy.2]
  have hm:0<hi+y:=by linarith [hy.1]
  have ht:t=0:=by
    apply le_antisymm
    · by_contra hneg;have H:=mul_pos hp (lt_of_not_ge hneg);linarith
    · by_contra hneg;have H:=mul_pos hm (show 0< -t by linarith);nlinarith
  simp [ht,Ucoord,Vcoord] at H0 H1 H2 H3
  have hx:x=0:=by linarith
  have hz:z=0:=by linarith
  exact hu (by simp [ht,hx,hz])

lemma evalFacet_from_max {E I:Type*}[AddCommGroup E][Module ℝ E]
    {a:I→E→ₗ[ℝ]ℝ}(good:GoodEval a){i:I}{u:E}(hu:u≠0)(hmax:∀ j,a j u≤a i u):
    (EvalFacet a i).Nonempty:=by
  obtain ⟨j,hj⟩:=good u hu
  have hp:0<a i u:=hj.trans_le (hmax j)
  refine ⟨(a i u)⁻¹•u,?_,?_⟩
  · intro k
    simp only [map_smul,smul_eq_mul]
    have H:=mul_le_mul_of_nonneg_left (hmax k) (inv_nonneg.mpr hp.le)
    simpa [hp.ne'] using H
  · simp [hp.ne']

lemma singleton_allowed (i:Lab):Allowed ({i}:Set Lab):=by
  constructor
  · exact ⟨i,rfl⟩
  · simp only [mem_singleton_iff]
    fin_cases i <;> decide

theorem base_facets {y:ℝ}(hy:y∈Ioo (-hi) hi)(i:Lab):(EvalFacet (baseEval y) i).Nonempty:=by
  obtain ⟨_,u,c,hu,hb,he⟩:=p_sufficient (singleton_allowed i)
  have heq:dot3 (p i) u=c:=(he i).mp (by simp)
  apply evalFacet_from_max (base_good hy) hu
  intro j
  simp only [baseEval,dot3Lin_apply,dot3_sub_left]
  rw [heq]
  linarith [hb j]

lemma base_cone (y:ℝ)(i:Lab):EvalCone (baseEval y) i=cone3 (axis y) i:=rfl
lemma base_total (y:ℝ):etotal (baseEval y)=total3 (axis y):=rfl
lemma base_map (y:ℝ):eMap (baseEval y) q=wach3 (axis y):=rfl

theorem base_total_pos (area:StripAreaLaw)(pyr:Pyramid3Law)(lin:LinearVolume3Law)
    {y:ℝ}(hy:y∈Ioo (-hi) hi)(hy1:y∈Icc (-1) 1):0<etotal (baseEval y):=by
  rw [base_total,total_axis area pyr lin hy hy1]
  exact div_pos (W_pos hy) (by norm_num)

#print axioms polar_convexHull
#print axioms base_good
#print axioms base_facets
end WinterW
