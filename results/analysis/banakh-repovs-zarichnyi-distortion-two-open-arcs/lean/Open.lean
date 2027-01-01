import Nearest
open scoped NNReal ENNReal
open Set Metric Filter Topology
namespace BRZ
noncomputable section
variable {X:Type*} [MetricSpace X] {f:ℝ→X}

/-- The two far-apart nearest points forbid an increase of the distance
to the subarc inside the ball of the current distance. -/
lemma no_upward (h:Control f) (hgp:GP1 X) {a b:ℝ}
    (ha:0<a) (hab:a<b) (hb:b<1) {x y:X} (hx:x∈good f a b)
    (hD:0<radius f a b x) (hxy:dist x y≤radius f a b x) :
    radius f a b y≤radius f a b x := by
  by_contra! hbad
  obtain ⟨u,hu,v,hv,hxu,hxv,hfar⟩:=nearest_pair h hgp ha hab hb hx hD
  have hyu : radius f a b x<dist y u := hbad.trans_le (infDist_le_dist_of_mem hu)
  have hyv : radius f a b x<dist y v := hbad.trans_le (infDist_le_dist_of_mem hv)
  have hc : dist y x≤radius f a b x := by rwa [dist_comm]
  have huc : dist u x≤radius f a b x := by rw [dist_comm,hxu]
  have hvc : dist v x≤radius f a b x := by rw [dist_comm,hxv]
  rcases hgp x y u v (radius f a b x) hc huc hvc with h1|h2|h3
  · exact (not_le_of_gt hyu h1)
  · exact (not_le_of_gt hyv h2)
  · exact (not_le_of_gt hfar h3)

/-- Positive-distance levels are locally constant on the good neighborhood. -/
lemma local_const (h:Control f) (hgp:GP1 X) {a b:ℝ}
    (ha:0<a) (hab:a<b) (hb:b<1) {x y:X} (hx:x∈good f a b) (hy:y∈good f a b)
    (hD:0<radius f a b x) (hxy:dist x y<radius f a b x/3) :
    radius f a b y=radius f a b x := by
  have H := radius_lip f a b x y
  have hyD : 0<radius f a b y := by linarith
  have hxy0 : dist x y≤radius f a b x := by linarith
  have hyx0 : dist y x≤radius f a b y := by rw [dist_comm]; linarith
  exact le_antisymm (no_upward h hgp ha hab hb hx hD hxy0)
    (no_upward h hgp ha hab hb hy hyD hyx0)

def level (f:ℝ→X) (a b r:ℝ) : Set X :=
  {x∈good f a b | radius f a b x=r}

lemma level_open (h:Control f) (hgp:GP1 X) {a b r:ℝ}
    (ha:0<a) (hab:a<b) (hb:b<1) (hr:0<r) : IsOpen (level f a b r) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hxU:x∈good f a b:=hx.1
  have hxD:radius f a b x=r:=hx.2
  have H : good f a b ∩ ball x (r/3)∈𝓝 x :=
    inter_mem ((good_open f a b).mem_nhds hxU) (ball_mem_nhds x (by positivity))
  apply mem_of_superset H
  intro y hy
  refine ⟨hy.1,?_⟩
  have hxy:dist x y<radius f a b x/3 := by rw [dist_comm,hxD]; exact hy.2
  exact (local_const h hgp ha hab hb hxU hy.1 (hxD.symm ▸ hr) hxy).trans hxD

lemma inner_good (h:Control f) {a b:ℝ} (ha:0<a) (hab:a<b) (hb:b<1) {t:ℝ}
    (ht:t∈Ioo a b) : f t∈good f a b := by
  have htI : t∈Icc a b:=⟨ht.1.le,ht.2.le⟩
  have hz : radius f a b (f t)=0 := radius_zero ⟨t,htI,rfl⟩
  have hlow0:=h.lower t (subarc_inside ha hb htI) a ⟨ha,hab.trans hb⟩
  have hlow1:=h.lower t (subarc_inside ha hb htI) b ⟨ha.trans hab,hb⟩
  rw [abs_of_pos (sub_pos.mpr ht.1)] at hlow0
  rw [abs_of_neg (sub_neg.mpr ht.2)] at hlow1
  have h0:0<dist (f t) (f a):=(mul_pos h.ellpos (sub_pos.mpr ht.1)).trans_le hlow0
  have h1:0<dist (f t) (f b):=(mul_pos h.ellpos (by linarith [ht.2] : 0< -(t-b))).trans_le hlow1
  change 2*radius f a b (f t)<dist (f t) (f a) ∧ 2*radius f a b (f t)<dist (f t) (f b)
  rw [hz,mul_zero]
  exact ⟨h0,h1⟩

lemma arc_good_inner {a b:ℝ} {x:X} (hx:x∈good f a b) (hxI:x∈arc f a b) :
    x∈f '' Ioo a b := by
  obtain ⟨t,ht,rfl⟩:=hxI
  refine ⟨t,⟨?_,?_⟩,rfl⟩
  · rcases ht.1.eq_or_lt with he|hl
    · subst t
      have H:2*radius f a b (f a)<dist (f a) (f a):=hx.1
      rw [dist_self] at H
      have hn : 0≤radius f a b (f a):=infDist_nonneg
      linarith
    · exact hl
  · rcases ht.2.eq_or_lt with he|hl
    · subst t
      have H:2*radius f a b (f b)<dist (f b) (f b):=hx.2
      rw [dist_self] at H
      have hn : 0≤radius f a b (f b):=infDist_nonneg
      linarith
    · exact hl

lemma connected_good (h:Control f) (hgp:GP1 X) {a b:ℝ}
    (ha:0<a) (hab:a<b) (hb:b<1) {V:Set X} (hV:IsConnected V)
    (hVU:V⊆good f a b) {p:X} (hp:p∈V) (hpD:radius f a b p=0) :
    V⊆arc f a b := by
  intro y hy
  have hclosed := (arc_compact h ha hb).isClosed
  apply (hclosed.mem_iff_infDist_zero (arc_nonempty f hab.le)).2
  change radius f a b y=0
  by_contra! hneq
  let r:=radius f a b y
  have hr:0<r:=lt_of_le_of_ne (show 0≤r from infDist_nonneg) (Ne.symm hneq)
  let W := level f a b r
  let O : Set X := {z | radius f a b z≠r}
  have hw : IsOpen W:=level_open h hgp ha hab hb hr
  have ho : IsOpen O := isOpen_ne.preimage (radius_continuous f a b)
  have hd : Disjoint W O := Set.disjoint_left.2 (fun z hz hzo=>hzo hz.2)
  have hcover : V ⊆ W∪O := by
    intro z hz
    by_cases hzD:radius f a b z=r
    · exact Or.inl ⟨hVU hz,hzD⟩
    · exact Or.inr hzD
  rcases hV.isPreconnected.subset_or_subset hw ho hd hcover with hleft|hright
  · have H : radius f a b p=r := (hleft hp).2
    rw [hpD] at H
    exact hr.ne' H.symm
  · exact (hright hy) rfl

theorem open_subarc (h:Control f) (hgp:GP1 X) [LocallyConnectedSpace X] {a b:ℝ}
    (ha:0<a) (hab:a<b) (hb:b<1) : IsOpen (f '' Ioo a b) := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  obtain ⟨t,ht,rfl⟩:=hp
  have hpU:=inner_good h ha hab hb ht
  have hpD:radius f a b (f t)=0 := radius_zero ⟨t,⟨ht.1.le,ht.2.le⟩,rfl⟩
  obtain ⟨V,hVU,hVo,hpV,hVc⟩:=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp (inferInstance : LocallyConnectedSpace X)
      (f t) (good f a b) ((good_open f a b).mem_nhds hpU)
  have hVI := connected_good h hgp ha hab hb hVc hVU hpV hpD
  have H : V⊆f '' Ioo a b := fun y hy=>arc_good_inner (hVU hy) (hVI hy)
  exact mem_of_superset (hVo.mem_nhds hpV) H

theorem open_interval (h:Control f) (hgp:GP1 X) [LocallyConnectedSpace X] :
    IsOpen (f '' Ioo (0:ℝ) 1) := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  obtain ⟨t,ht,rfl⟩:=hp
  let a:=t/2
  let b:=(t+1)/2
  have ha:0<a := by dsimp [a]; linarith [ht.1]
  have hab:a<b := by dsimp [a,b]; linarith
  have hb:b<1 := by dsimp [b]; linarith [ht.2]
  have hat:a<t := by dsimp [a]; linarith [ht.1]
  have htb:t<b := by dsimp [b]; linarith [ht.2]
  have ho:=open_subarc h hgp ha hab hb
  have hx : f t∈f '' Ioo a b := ⟨t,⟨hat,htb⟩,rfl⟩
  exact mem_of_superset (ho.mem_nhds hx) (image_mono (fun x h=>⟨ha.trans h.1,h.2.trans hb⟩))

end
end BRZ
