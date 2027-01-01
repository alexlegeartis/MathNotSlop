import Triode
open Set Metric Filter Topology
namespace BRZ
noncomputable section

/-- A continuous real parametrization of a ray (constant outside [0,1]). -/
def clip (a:ℝ) : RayParameter :=
  ⟨max 0 (min 1 a),⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩⟩
def rayMap (i:Fin 3) (a:ℝ) : Triode := rayPoint i (clip a)

lemma clip_at (a:RayParameter) : clip (a:ℝ)=a := by
  apply Subtype.ext
  exact max_eq_right (le_min zero_le_one a.property.1) |>.trans (min_eq_right a.property.2)

lemma rayMap_at (i:Fin 3) (a:RayParameter) : rayMap i a=rayPoint i a := by
  rw [rayMap,clip_at]

lemma continuous_rayMap (i:Fin 3) : Continuous (rayMap i) := by
  have H : Continuous (fun t:ℝ=>max 0 (min 1 t)) :=
    continuous_const.max (continuous_const.min continuous_id)
  have HA : Continuous (fun t:ℝ=>axis i (clip t:ℝ)) := by
    apply continuous_pi
    intro j
    by_cases hj:j=i
    · simpa [axis,hj,clip] using H
    · simpa [axis,hj] using (continuous_const : Continuous (fun _t:ℝ=>(0:ℝ)))
  exact HA.subtype_mk _

def segment (i:Fin 3) (a b:RayParameter) : Set Triode :=
  rayMap i '' Icc (min (a:ℝ) b) (max (a:ℝ) b)

lemma preconnected_segment (i:Fin 3) (a b:RayParameter) : IsPreconnected (segment i a b) :=
  isPreconnected_Icc.image _ (continuous_rayMap i).continuousOn

lemma segment_left (i:Fin 3) (a b:RayParameter) : rayPoint i a∈segment i a b :=
  ⟨a,⟨min_le_left _ _,le_max_left _ _⟩,rayMap_at i a⟩
lemma segment_right (i:Fin 3) (a b:RayParameter) : rayPoint i b∈segment i a b :=
  ⟨b,⟨min_le_right _ _,le_max_right _ _⟩,rayMap_at i b⟩

lemma between_mem {a b:RayParameter} {c:ℝ}
    (hc:c∈Icc (min (a:ℝ) b) (max (a:ℝ) b)) : c∈Icc (0:ℝ) 1 :=
  ⟨(le_min a.property.1 b.property.1).trans hc.1,hc.2.trans (max_le a.property.2 b.property.2)⟩

lemma between_dist {a b c:ℝ} (hc:c∈Icc (min a b) (max a b)) : |c-a|≤|b-a| := by
  rcases le_total a b with h|h
  · rw [min_eq_left h,max_eq_right h] at hc
    rw [abs_of_nonneg (sub_nonneg.mpr hc.1),abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [hc.2]
  · rw [min_eq_right h,max_eq_left h] at hc
    rw [abs_of_nonpos (sub_nonpos.mpr hc.2),abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [hc.1]

lemma same_ray_segment_in_ball (i:Fin 3) (a b:RayParameter) {r:ℝ}
    (h:rayPoint i b∈ball (rayPoint i a) r) :
    segment i a b⊆ball (rayPoint i a) r := by
  rintro z ⟨c,hc,rfl⟩
  let c' : RayParameter := ⟨c,between_mem hc⟩
  have H:=between_dist hc
  change dist (rayMap i c) (rayPoint i a)<r
  rw [show c=(c':ℝ) by rfl,rayMap_at,rayPoint_dist,rayDist,if_pos rfl]
  rw [mem_ball,rayPoint_dist,rayDist,if_pos rfl] at h
  exact H.trans_lt h

lemma other_ray_segment_in_ball {i j:Fin 3} (hne:i≠j) (a b:RayParameter) {r:ℝ}
    (h:rayPoint j b∈ball (rayPoint i a) r) :
    segment j zeroParam b⊆ball (rayPoint i a) r := by
  rintro z ⟨c,hc,rfl⟩
  let c' : RayParameter := ⟨c,between_mem hc⟩
  have hc' : c≤(b:ℝ) := hc.2.trans_eq (max_eq_right b.property.1)
  change dist (rayMap j c) (rayPoint i a)<r
  rw [show c=(c':ℝ) by rfl,rayMap_at,rayPoint_dist,rayDist,if_neg (Ne.symm hne)]
  rw [mem_ball,rayPoint_dist,rayDist,if_neg (Ne.symm hne)] at h
  exact (max_le_max hc' le_rfl).trans_lt h

lemma apex_in_ball_of_other {i j:Fin 3} (hne:i≠j) (a b:RayParameter) {r:ℝ}
    (h:rayPoint j b∈ball (rayPoint i a) r) :
    rayPoint i zeroParam∈ball (rayPoint i a) r := by
  rw [mem_ball,rayPoint_dist,rayDist,if_neg (Ne.symm hne)] at h
  rw [mem_ball,rayPoint_dist,rayDist,if_pos rfl]
  change |0-(a:ℝ)|<r
  rw [zero_sub,abs_neg,abs_of_nonneg a.property.1]
  exact (le_max_right (b:ℝ) a).trans_lt h

lemma triode_ball_preconnected (x:Triode) (r:ℝ) : IsPreconnected (ball x r) := by
  apply isPreconnected_of_forall x
  intro y hy
  obtain ⟨i,a,rfl⟩:=rayPoint_repr x
  obtain ⟨j,b,rfl⟩:=rayPoint_repr y
  by_cases he:i=j
  · subst j
    exact ⟨segment i a b,same_ray_segment_in_ball i a b hy,
      segment_left i a b,segment_right i a b,preconnected_segment i a b⟩
  · have hO:=apex_in_ball_of_other he a b hy
    refine ⟨segment i a zeroParam ∪ segment j zeroParam b,?_ ,
      Or.inl (segment_left i a zeroParam),Or.inr (segment_right j zeroParam b),?_⟩
    · exact union_subset (same_ray_segment_in_ball i a zeroParam hO)
        (other_ray_segment_in_ball he a b hy)
    · apply (preconnected_segment i a zeroParam).union apex
      · rw [←rayPoint_zero i]
        exact segment_right i a zeroParam
      · rw [←rayPoint_zero j]
        exact segment_left j zeroParam b
      · exact preconnected_segment j zeroParam b

theorem triode_locallyConnected : LocallyConnectedSpace Triode := by
  apply locallyConnectedSpace_iff_subsets_isOpen_isConnected.mpr
  intro x U hU
  obtain ⟨r,hr,hsub⟩:=Metric.mem_nhds_iff.mp hU
  have hx : x∈ball x r:=mem_ball_self hr
  exact ⟨ball x r,hsub,isOpen_ball,hx,⟨⟨x,hx⟩,triode_ball_preconnected x r⟩⟩

end
end BRZ
