import Distortion
import RayConnected
open scoped NNReal ENNReal
open Set Metric Filter Topology
namespace BRZ
noncomputable section

/-- The horizontal open interval, centered at the apex. It is the original
[-1,1] horizontal arm after reparametrizing by t ↦ 2t-1 and deleting endpoints. -/
def horizontal (t:UnitInterval) : Triode :=
  if (1/2:ℝ)≤(t:ℝ) then rayMap 0 (2*(t:ℝ)-1) else rayMap 1 (1-2*(t:ℝ))

lemma clip_coe {a:ℝ} (ha:0≤a) (hb:a≤1) : (clip a:ℝ)=a := by
  change max (0:ℝ) (min 1 a)=a
  rw [min_eq_right hb,max_eq_right ha]

lemma rayMap_dist (i j:Fin 3) (a b:ℝ) :
    dist (rayMap i a) (rayMap j b)=rayDist i j (clip a) (clip b) := rayPoint_dist i j _ _

lemma horizontal_dist_pos {s t:UnitInterval} (hs:(1/2:ℝ)≤(s:ℝ)) (ht:(1/2:ℝ)≤(t:ℝ)) :
    dist (horizontal s) (horizontal t)=2*dist s t := by
  rw [horizontal,if_pos hs,horizontal,if_pos ht,rayMap_dist,rayDist,if_pos rfl,
    clip_coe (by linarith) (by linarith [s.property.2]),
    clip_coe (by linarith) (by linarith [t.property.2])]
  change |(2*(s:ℝ)-1)-(2*(t:ℝ)-1)|=2*|(s:ℝ)-(t:ℝ)|
  rw [show (2*(s:ℝ)-1)-(2*(t:ℝ)-1)=2*((s:ℝ)-(t:ℝ)) by ring,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]

lemma horizontal_dist_neg {s t:UnitInterval} (hs:(s:ℝ)<1/2) (ht:(t:ℝ)<1/2) :
    dist (horizontal s) (horizontal t)=2*dist s t := by
  rw [horizontal,if_neg (not_le_of_gt hs),horizontal,if_neg (not_le_of_gt ht),rayMap_dist,rayDist,if_pos rfl,
    clip_coe (by linarith) (by linarith [s.property.1]),
    clip_coe (by linarith) (by linarith [t.property.1])]
  change |(1-2*(s:ℝ))-(1-2*(t:ℝ))|=2*|(s:ℝ)-(t:ℝ)|
  rw [show (1-2*(s:ℝ))-(1-2*(t:ℝ))= -(2*((s:ℝ)-(t:ℝ))) by ring,abs_neg,abs_mul,
    abs_of_nonneg (by norm_num : (0:ℝ)≤2)]

lemma horizontal_cross {s t:UnitInterval} (hs:(1/2:ℝ)≤(s:ℝ)) (ht:(t:ℝ)<1/2) :
    dist (horizontal s) (horizontal t)=max (2*(s:ℝ)-1) (1-2*(t:ℝ)) := by
  rw [horizontal,if_pos hs,horizontal,if_neg (not_le_of_gt ht),rayMap_dist,rayDist,if_neg (by decide : (0:Fin 3)≠1),
    clip_coe (by linarith) (by linarith [s.property.2]),
    clip_coe (by linarith) (by linarith [t.property.1])]

lemma horizontal_cross_bounds {s t:UnitInterval} (hs:(1/2:ℝ)≤(s:ℝ)) (ht:(t:ℝ)<1/2) :
    dist s t≤dist (horizontal s) (horizontal t) ∧ dist (horizontal s) (horizontal t)≤2*dist s t := by
  rw [horizontal_cross hs ht]
  change |(s:ℝ)-(t:ℝ)|≤_ ∧ _≤2*|(s:ℝ)-(t:ℝ)|
  rw [abs_of_nonneg (by linarith : 0≤(s:ℝ)-(t:ℝ))]
  constructor
  · linarith [le_max_left (2*(s:ℝ)-1) (1-2*(t:ℝ)),le_max_right (2*(s:ℝ)-1) (1-2*(t:ℝ))]
  · exact max_le (by linarith) (by linarith)

theorem horizontal_bounds (s t:UnitInterval) :
    dist s t≤dist (horizontal s) (horizontal t) ∧ dist (horizontal s) (horizontal t)≤2*dist s t := by
  by_cases hs:(1/2:ℝ)≤(s:ℝ)
  · by_cases ht:(1/2:ℝ)≤(t:ℝ)
    · rw [horizontal_dist_pos hs ht]; exact ⟨by linarith [dist_nonneg (x:=s) (y:=t)],le_rfl⟩
    · exact horizontal_cross_bounds hs (lt_of_not_ge ht)
  · by_cases ht:(1/2:ℝ)≤(t:ℝ)
    · simpa only [dist_comm] using horizontal_cross_bounds ht (lt_of_not_ge hs)
    · rw [horizontal_dist_neg (lt_of_not_ge hs) (lt_of_not_ge ht)]
      exact ⟨by linarith [dist_nonneg (x:=s) (y:=t)],le_rfl⟩

lemma horizontal_injective : Function.Injective horizontal := by
  intro s t hst
  have H := (horizontal_bounds s t).1
  rw [hst,dist_self] at H
  exact dist_eq_zero.mp (le_antisymm H dist_nonneg)

lemma horizontal_embedding : IsEmbedding horizontal := by
  have hlip : LipschitzWith 2 horizontal := LipschitzWith.of_dist_le_mul fun s t=>(horizontal_bounds s t).2
  have hanti : AntilipschitzWith 1 horizontal := AntilipschitzWith.of_le_mul_dist fun s t=>by simpa using (horizontal_bounds s t).1
  exact hanti.isEmbedding hlip.continuous

def half : UnitInterval := ⟨1/2,by constructor <;> norm_num⟩

lemma horizontal_forward : lipForward horizontal=2 := by
  apply le_antisymm
  · apply sSup_le
    rintro r ⟨s,t,hn,rfl⟩
    change ENNReal.ofReal (dist (horizontal s) (horizontal t)/dist s t)≤2
    have H := (div_le_iff₀ (dist_pos.mpr hn)).2 ((horizontal_bounds s t).2)
    simpa using ENNReal.ofReal_le_ofReal H
  · have hne : half≠twoThird := by
      intro h; have H:=congrArg Subtype.val h; norm_num [half,twoThird] at H
    have H:=forward_ge (f:=horizontal) hne
    rw [horizontal_dist_pos (by norm_num [half]) (by norm_num [twoThird])] at H
    rw [mul_div_cancel_right₀ _ (dist_pos.mpr hne).ne'] at H
    simpa using H

lemma horizontal_backward : lipBackward horizontal=1 := by
  apply le_antisymm
  · apply sSup_le
    rintro r ⟨s,t,hn,rfl⟩
    change ENNReal.ofReal (dist s t/dist (horizontal s) (horizontal t))≤1
    have H := (div_le_one (dist_pos.mpr (horizontal_injective.ne hn))).2 (horizontal_bounds s t).1
    simpa using ENNReal.ofReal_le_ofReal H
  · have H:=backward_ge (f:=horizontal) (Ne.symm thirds_ne)
    rw [horizontal_cross (s:=twoThird) (t:=third) (by norm_num [twoThird]) (by norm_num [third])] at H
    have e : dist twoThird third= (1/3:ℝ) := by change |(2/3:ℝ)-1/3|=1/3; norm_num
    rw [e] at H
    simp [third,twoThird] at H
    norm_num at H
    exact H

theorem horizontal_distortion : distortion horizontal=2 := by
  rw [distortion,horizontal_forward,horizontal_backward,mul_one]

lemma horizontal_half : horizontal half=apex := by
  rw [horizontal,if_pos (by norm_num [half])]
  change rayMap 0 (2*(1/2:ℝ)-1)=apex
  rw [show 2*(1/2:ℝ)-1=0 by norm_num]
  change rayMap 0 (zeroParam:ℝ)=apex
  rw [rayMap_at,rayPoint_zero]

lemma horizontal_coord_vertical (t:UnitInterval) : (horizontal t).val (2:Fin 3)=0 := by
  unfold horizontal
  split_ifs <;> simp [rayMap,rayPoint,axis]

theorem horizontal_notOpen : ¬IsOpen (range horizontal) := by
  intro hOpen
  have hA : apex∈range horizontal:=⟨half,horizontal_half⟩
  obtain ⟨r,hr,hB⟩:=Metric.isOpen_iff.mp hOpen apex hA
  let e:=min (r/2) (1/2)
  have he:0<e:=lt_min (by positivity) (by norm_num)
  have he1:e≤1 := (min_le_right _ _).trans (by norm_num)
  let a:RayParameter:=⟨e,he.le,he1⟩
  have hb : rayPoint 2 a∈ball apex r := by
    rw [mem_ball,←rayPoint_zero (2:Fin 3),rayPoint_dist,rayDist,if_pos rfl]
    change |e-0|<r
    rw [sub_zero,abs_of_pos he]
    exact (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨t,ht⟩:=hB hb
  have H := congrArg (fun z:Triode=>z.val (2:Fin 3)) ht
  rw [horizontal_coord_vertical,rayPoint_coord,if_pos rfl] at H
  exact he.ne' H.symm

/-- The original NP₁ triode gives the non-open interval at precisely the
distortion threshold. This is a cited antecedent, now also checked directly. -/
theorem sharp_threshold : NP1 Triode ∧ LocallyConnectedSpace Triode ∧
    IsEmbedding horizontal ∧ distortion horizontal=2 ∧ ¬IsOpen (range horizontal) :=
  ⟨triode_NP,triode_locallyConnected,horizontal_embedding,horizontal_distortion,horizontal_notOpen⟩

end
end BRZ
