import Faces

set_option autoImplicit false
noncomputable section
open Set
open scoped BigOperators
namespace WinterW

def axis (y:ℝ):V3:=(0,y,0)
def target (h:ℝ):V3:=(0,0,h)

def box : Set V3:={v | |v.1|<1/8 ∧ |v.2.1|<1/8 ∧ |v.2.2|<1/8}

lemma box_open:IsOpen box:=by
  change IsOpen ({v:V3 | |v.1|<1/8}∩({v:V3 | |v.2.1|<1/8}∩{v:V3 | |v.2.2|<1/8}))
  exact (isOpen_lt continuous_fst.abs continuous_const).inter
    ((isOpen_lt (continuous_fst.comp continuous_snd).abs continuous_const).inter
      (isOpen_lt (continuous_snd.comp continuous_snd).abs continuous_const))

lemma zero_box:(0:V3)∈box:=by norm_num [box]

def wp (v:V3)(i:Lab):ℝ:=
  match i.val with
  | 0=>(1+v.1+v.2.1+v.2.2)/4
  | 1=>(1+v.1-v.2.1-v.2.2)/4
  | 2=>(1-v.1+v.2.1-v.2.2)/4
  | 3=>(1-v.1-v.2.1+v.2.2)/4
  | _=>0

def wq (v:V3)(i:Lab):ℝ:=
  match i.val with
  | 0=>1/8+v.1/2
  | 1=>1/8+v.2.1/2
  | 2=>1/8-v.1/2
  | 3=>1/8-v.2.1/2
  | 4=>1/4+(v.2.2-(1/8-v.2.1/2)/4)/2
  | _=>1/4-(v.2.2-(1/8-v.2.1/2)/4)/2

lemma wp_nonneg {v:V3}(hv:v∈box)(i:Lab):0≤wp v i:=by
  have Hx:=abs_lt.mp hv.1
  have Hy:=abs_lt.mp hv.2.1
  have Hz:=abs_lt.mp hv.2.2
  fin_cases i <;> simp [wp] <;> linarith [Hx.1,Hx.2,Hy.1,Hy.2,Hz.1,Hz.2]
lemma wq_nonneg {v:V3}(hv:v∈box)(i:Lab):0≤wq v i:=by
  have Hx:=abs_lt.mp hv.1
  have Hy:=abs_lt.mp hv.2.1
  have Hz:=abs_lt.mp hv.2.2
  fin_cases i <;> simp [wq] <;> linarith [Hx.1,Hx.2,Hy.1,Hy.2,Hz.1,Hz.2]

lemma wp_sum (v:V3):∑ i:Lab, wp v i=1:=by
  simp [Fin.sum_univ_succ,wp]
  ring
lemma wq_sum (v:V3):∑ i:Lab, wq v i=1:=by
  simp [Fin.sum_univ_succ,wq]
  ring

lemma p_combination (v:V3):∑ i:Lab, wp v i • p i=v:=by
  rcases v with ⟨x,y,z⟩
  ext <;> simp [Fin.sum_univ_succ,wp,p] <;> ring
lemma q_combination (v:V3):∑ i:Lab, wq v i • q i=v:=by
  rcases v with ⟨x,y,z⟩
  ext <;> simp [Fin.sum_univ_succ,wq,q] <;> ring

lemma box_P:box⊆P:=by
  intro v hv
  exact mem_convexHull_of_exists_fintype (wp v) p (wp_nonneg hv) (wp_sum v)
    (fun i=>mem_range_self i) (p_combination v)
lemma box_Q:box⊆Q:=by
  intro v hv
  exact mem_convexHull_of_exists_fintype (wq v) q (wq_nonneg hv) (wq_sum v)
    (fun i=>mem_range_self i) (q_combination v)

theorem origin_P:(0:V3)∈interior P:=
  interior_maximal box_P box_open zero_box
theorem origin_Q:(0:V3)∈interior Q:=
  interior_maximal box_Q box_open zero_box

lemma p_mem (i:Lab):p i∈P:=subset_convexHull ℝ _ (mem_range_self i)
lemma q_mem (i:Lab):q i∈Q:=subset_convexHull ℝ _ (mem_range_self i)

theorem axis_interior {y:ℝ}(hy:y∈Ioo (-hi) hi):axis y∈interior P:=by
  have hhi:0<hi:=by linarith [hi_gt]
  by_cases h0:y=0
  · subst y;exact origin_P
  · by_cases hp:0<y
    · have hsegment:axis y∈openSegment ℝ (0:V3) (p 4):=by
        refine ⟨1-y/hi,y/hi,?_,div_pos hp hhi,by ring,?_⟩
        · have hv:(y/hi)<1:=(div_lt_one hhi).mpr hy.2
          linarith
        · simp [axis];field_simp [hhi.ne']
      exact (convex_convexHull ℝ _).openSegment_interior_self_subset_interior origin_P (p_mem 4) hsegment
    · have hn:y<0:=lt_of_le_of_ne (le_of_not_gt hp) h0
      have hsegment:axis y∈openSegment ℝ (0:V3) (p 5):=by
        refine ⟨1-(-y)/hi,(-y)/hi,?_,div_pos (by linarith) hhi,by ring,?_⟩
        · have hv:((-y)/hi)<1:=(div_lt_one hhi).mpr (by linarith [hy.1])
          linarith
        · simp [axis];field_simp [hhi.ne']
      exact (convex_convexHull ℝ _).openSegment_interior_self_subset_interior origin_P (p_mem 5) hsegment

theorem target_interior {h:ℝ}(hh:h∈Ioo (-1) 1):target h∈interior Q:=by
  by_cases h0:h=0
  · subst h;exact origin_Q
  · by_cases hp:0<h
    · have hs:target h∈openSegment ℝ (0:V3) (q 4):=by
        refine ⟨1-h,h,by linarith [hh.2],hp,by ring,?_⟩
        simp [target]
      exact (convex_convexHull ℝ _).openSegment_interior_self_subset_interior origin_Q (q_mem 4) hs
    · have hn:h<0:=lt_of_le_of_ne (le_of_not_gt hp) h0
      have hs:target h∈openSegment ℝ (0:V3) (q 5):=by
        refine ⟨1+h,-h,by linarith [hh.1],by linarith,by ring,?_⟩
        simp [target]
      exact (convex_convexHull ℝ _).openSegment_interior_self_subset_interior origin_Q (q_mem 5) hs

#print axioms origin_P
#print axioms origin_Q
#print axioms axis_interior
#print axioms target_interior
end WinterW
