import Connected
open Set Filter
open scoped Topology
namespace ISMean
noncomputable section

def above (z : D) : Set D := {x | meetD z x=height z ∧ height z<height x}
def outside (z : D) : Set D := {x | meetD z x<height z}
lemma above_outside (z : D) : Disjoint (above z) (outside z) := by
  rw [Set.disjoint_left]
  intro x hx hy
  exact (ne_of_lt hy) hx.1

lemma cut_cover (z x : D) (hne : x≠z) : x∈above z ∪ outside z := by
  have H := meetD_left z x
  rcases lt_or_eq_of_le H with h|h
  · exact Or.inr h
  · left
    refine ⟨h,?_⟩
    have Hpos := dist_pos.mpr (Ne.symm hne)
    rw [dist_meetD,h] at Hpos
    linarith

lemma outside_open (z : D) : IsOpen (outside z) := by
  apply isOpen_lt _ continuous_const
  unfold meetD
  exact ((continuous_const.add height_cont).sub (continuous_const.dist continuous_id)).div_const _

lemma above_open (z : D) : IsOpen (above z) := by
  rw [Metric.isOpen_iff]
  intro x hx
  refine ⟨height x-height z,sub_pos.mpr hx.2,?_⟩
  intro y hy
  change dist y x<height x-height z at hy
  by_contra hn
  by_cases hyz : y=z
  · subst y
    rw [dist_meetD,hx.1] at hy
    linarith
  · have H := cut_cover z y hyz
    have hout : y∈outside z := H.resolve_left hn
    have Hm := meetD_trans z x y
    rw [hx.1] at Hm
    have hxy : meetD x y≤meetD z y := by
      by_contra h
      push_neg at h
      have hh := lt_min hout h
      exact (not_lt_of_ge Hm) hh
    have Hright := meetD_right x y
    rw [dist_comm,dist_meetD] at hy
    change meetD z y<height z at hout
    linarith
lemma cut_mem {z x y : D} {S : Set D} (hS : IsPreconnected S)
    (hx : x∈S) (hy : y∈S) (ha : x∈above z) (hb : y∈outside z) : z∈S := by
  by_contra hn
  have H : S⊆above z ∪ outside z := fun w hw=>cut_cover z w (by
    rintro rfl; exact hn hw)
  obtain ⟨w,hw,hwa,hwb⟩ := hS _ _ (above_open z) (outside_open z) H
    ⟨x,hx,ha⟩ ⟨y,hy,hb⟩
  exact Set.disjoint_left.mp (above_outside z) hwa hwb

lemma meet_radial (a : Addr) (v s : Ht) (hvs : v≤s) :
    meetD (q a v) (q a s)=(v:ℝ) := by
  rw [meetD_q,meet,shared_self]
  change min (min (v:ℝ) (s:ℝ)) 1=(v:ℝ)
  have hv : (v:ℝ)≤(s:ℝ) := hvs
  rw [min_eq_left hv,min_eq_left v.2.2]

lemma radial_cut (a : Addr) (v s : Ht) (hv : meetD (q a s) (y : D)<(v:ℝ))
    (hvs : (v:ℝ)<(s:ℝ)) :
    q a s∈above (q a v) ∧ y∈outside (q a v) := by
  have H := meet_radial a v s hvs.le
  refine ⟨⟨H,hvs⟩,?_⟩
  change meetD (q a v) y<(v:ℝ)
  by_contra hn
  push_neg at hn
  have H' := meetD_trans (q a s) (q a v) y
  rw [meetD_symm (q a s) (q a v),H,min_eq_left hn] at H'
  linarith

lemma separates_distinct (x y : D) (hxy : x≠y) :
    ∃ z, x∈above z ∧ y∈outside z ∨ y∈above z ∧ x∈outside z := by
  have H₀ := meetD_nonneg x y
  have Hx := meetD_left x y
  have Hy := meetD_right x y
  have hdist := dist_pos.mpr hxy
  rw [dist_meetD] at hdist
  have H : meetD x y<height x ∨ meetD x y<height y := by
    rcases lt_or_eq_of_le Hx with h|h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  rcases H with h|h
  · obtain ⟨a,s,rfl⟩ := q_surj x
    rw [height_q] at Hx h
    let v : Ht := ⟨(meetD (q a s) y+(s:ℝ))/2,by linarith [s.2.1],by linarith [s.2.2]⟩
    exact ⟨q a v,Or.inl (radial_cut a v s (by change _<(_+_)/2; linarith [h]) (by change (_+_)/2<_; linarith [h]))⟩
  · obtain ⟨a,s,rfl⟩ := q_surj y
    rw [meetD_symm x (q a s)] at H₀ Hy h
    rw [height_q] at Hy h
    let v : Ht := ⟨(meetD (q a s) x+(s:ℝ))/2,by linarith [s.2.1],by linarith [s.2.2]⟩
    exact ⟨q a v,Or.inr (radial_cut a v s (by change _<(_+_)/2; linarith [h]) (by change (_+_)/2<_; linarith [h]))⟩

#print axioms cut_mem
#print axioms separates_distinct
end
end ISMean
