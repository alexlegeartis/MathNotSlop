import Combinatorics
import Mathlib.Analysis.Convex.Extreme

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace WinterW

section Generic
variable {E I:Type*} [AddCommGroup E] [Module ℝ E]

lemma hull_upper (v:I→E)(l:E→ₗ[ℝ]ℝ)(c:ℝ)(hb:∀ i,l (v i)≤c)
    {x:E}(hx:x∈convexHull ℝ (range v)):l x≤c:=by
  let H:Set E:={x | l x≤c}
  have hh:Convex ℝ H:=by
    intro x hx y hy a b ha hb' hab
    change l (a•x+b•y)≤c
    change l x≤c at hx
    change l y≤c at hy
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    have H1:=mul_le_mul_of_nonneg_left hx ha
    have H2:=mul_le_mul_of_nonneg_left hy hb'
    nlinarith [congrArg (fun r:ℝ=>r*c) hab]
  exact convexHull_min (by rintro _ ⟨i,rfl⟩;exact hb i) hh hx

/-- Exact support-face/hull identity: every point on a supporting
hyperplane of the genuine convex hull is a convex combination of
precisely its maximizing listed vertices. -/
theorem hull_face (v:I→E)(l:E→ₗ[ℝ]ℝ)(c:ℝ)(hb:∀ i,l (v i)≤c):
    convexHull ℝ (v '' {i | l (v i)=c})=
      {x | x∈convexHull ℝ (range v) ∧ l x=c}:=by
  ext x
  constructor
  · intro hx
    let H:Set E:={x | x∈convexHull ℝ (range v)∧l x=c}
    have hc:Convex ℝ H:=by
      rintro u ⟨hu,heu⟩ w ⟨hw,hew⟩ a b ha hb' hab
      refine ⟨convex_convexHull ℝ _ hu hw ha hb' hab,?_⟩
      rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,heu,hew,←add_mul,hab,one_mul]
    exact convexHull_min (by rintro _ ⟨i,hi,rfl⟩;exact ⟨subset_convexHull ℝ _ (mem_range_self i),hi⟩) hc hx
  · rintro ⟨hx,hxc⟩
    obtain ⟨J,inst,w,z,hw0,hw1,hz,hxw⟩:=mem_convexHull_iff_exists_fintype.mp hx
    letI : Fintype J:=inst
    have hbz:∀ j,l (z j)≤c:=by intro j;obtain ⟨i,hi⟩:=hz j;rw [←hi];exact hb i
    have hsumval:∑ j:J,w j*l (z j)=c:=by
      calc
        _=l (∑ j:J,w j•z j):=by simp [map_sum,map_smul,smul_eq_mul]
        _=c:=by rw [hxw,hxc]
    have hgap:∑ j:J,w j*(c-l (z j))=0:=by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib,←Finset.sum_mul,hw1,one_mul,hsumval,sub_self]
    have zero_gap:∀ j:J,w j*(c-l (z j))=0:=by
      intro j
      exact ((Finset.sum_eq_zero_iff_of_nonneg (fun j _=>mul_nonneg (hw0 j) (sub_nonneg.mpr (hbz j)))).mp hgap) j (Finset.mem_univ _)
    classical
    let T:Finset J:=Finset.univ.filter (fun j=>w j≠0)
    have hsumT:∑ j∈T,w j=1:=by
      rw [show (∑ j∈T,w j)=(∑ j:J,w j) from by
        unfold T
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro j _;split_ifs <;> simp_all]
      exact hw1
    have hcombT:∑ j∈T,w j•z j=x:=by
      rw [show (∑ j∈T,w j•z j)=(∑ j:J,w j•z j) from by
        unfold T
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro j _;split_ifs <;> simp_all]
      exact hxw
    rw [←hcombT]
    apply (convex_convexHull ℝ _).sum_mem (fun j _=>hw0 j) hsumT
    intro j hj
    have hn:(w j)≠0:=(Finset.mem_filter.mp hj).2
    have hval:l (z j)=c:=by
      have hh:=(mul_eq_zero.mp (zero_gap j)).resolve_left hn
      linarith
    obtain ⟨i,hi⟩:=hz j
    have hiF:i∈{i:I|l (v i)=c}:=by change l (v i)=c;rw [hi,hval]
    exact subset_convexHull ℝ _ ⟨i,hiF,hi⟩

/-- A singleton exposed vertex is genuinely an extreme point of
the convex hull. Conversely every extreme point belongs to the
finite generator set (Mathlib theorem). -/
theorem exposed_vertex_extreme (v:I→E)(l:E→ₗ[ℝ]ℝ)(c:ℝ)(i:I)
    (hb:∀ j,l (v j)≤c)(he:∀ j,j=i↔l (v j)=c):
    v i∈(convexHull ℝ (range v)).extremePoints ℝ:=by
  rw [mem_extremePoints_iff_left]
  refine ⟨subset_convexHull ℝ _ (mem_range_self i),?_⟩
  intro x hx y hy hseg
  obtain ⟨a,b,ha,hb',hab,hcomb⟩:=hseg
  have HX:=hull_upper v l c hb hx
  have HY:=hull_upper v l c hb hy
  have hc:l (v i)=c:=(he i).mp rfl
  have hlin:=congrArg l hcomb
  simp only [map_add,map_smul,smul_eq_mul,hc] at hlin
  have heX:l x=c:=by
    by_contra hn
    have Hlt:l x<c:=lt_of_le_of_ne HX hn
    have H1:=mul_lt_mul_of_pos_left Hlt ha
    have H2:=mul_le_mul_of_nonneg_left HY hb'.le
    nlinarith [congrArg (fun t:ℝ=>t*c) hab]
  have hxF:x∈{x:E | x∈convexHull ℝ (range v)∧l x=c}:=⟨hx,heX⟩
  rw [←hull_face v l c hb] at hxF
  have HS:{j:I|l (v j)=c}={i}:=by ext j;exact (he j).symm
  rw [HS,Set.image_singleton,convexHull_singleton] at hxF
  exact hxF

end Generic

theorem dotK_sym (k:ℕ)(v u:Space k):dotK k v u=dotK k u v:=by
  induction k with
  | zero=>change dot3 v u=dot3 u v;unfold dot3;ring
  | succ k ih=>
    rw [dotK_succ,dotK_succ,ih v.1 u.1]
    ring

theorem actual_supportFace (k:ℕ)(v:Idx k→Space k)(u:Space k)(c:ℝ)
    (hb:∀ i,scoreK k v u i≤c):
    convexHull ℝ (v '' {i | scoreK k v u i=c})=
      {x | x∈convexHull ℝ (range v) ∧ dotK k x u=c}:=by
  have H:=hull_face v (dotK k u) c (fun i=>by rw [dotK_sym k u (v i)];exact hb i)
  simpa only [scoreK,dotK_sym k u] using H

theorem verticesP_actual (k:ℕ):(PK k).extremePoints ℝ=range (pK k):=by
  apply le_antisymm
  · exact extremePoints_convexHull_subset
  · rintro _ ⟨i,rfl⟩
    obtain ⟨u,c,hb,he⟩:=singleton_K k i
    apply exposed_vertex_extreme (pK k) (dotK k u) c i
    · intro j;rw [dotK_sym k u (pK k j)];exact hb j
    · intro j;rw [dotK_sym k u (pK k j)];exact he j

theorem verticesQ_actual (k:ℕ):(QK k).extremePoints ℝ=range (qK k):=by
  apply le_antisymm
  · exact extremePoints_convexHull_subset
  · rintro _ ⟨i,rfl⟩
    obtain ⟨u,c,hb,he⟩:=(facesK_equiv k {i}).mp (singleton_K k i)
    apply exposed_vertex_extreme (qK k) (dotK k u) c i
    · intro j;rw [dotK_sym k u (qK k j)];exact hb j
    · intro j;rw [dotK_sym k u (qK k j)];exact he j

/-- Actual polar of translated higher-dimensional convex hull is
the set specified by all the vertex inequalities. -/
theorem actual_polarK (k:ℕ)(x u:Space k):
    (∀ i:Idx k,dotK k (pK k i-x) u≤1)↔∀ v∈PK k,dotK k (v-x) u≤1:=by
  constructor
  · intro h v hv
    have H:∀ i,dotK k u (pK k i)≤1+dotK k u x:=by
      intro i
      have hi:=h i
      rw [dotK_sym k _ u,map_sub] at hi
      linarith
    have hh:=hull_upper (pK k) (dotK k u) (1+dotK k u x) H hv
    rw [dotK_sym k _ u,map_sub]
    linarith
  · intro h i
    exact h (pK k i) (subset_convexHull ℝ _ (mem_range_self i))

#print axioms hull_face
#print axioms exposed_vertex_extreme
#print axioms actual_supportFace
#print axioms verticesP_actual
#print axioms verticesQ_actual
#print axioms actual_polarK
end WinterW
