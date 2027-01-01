import Necks
open Set Filter Topology MeasureTheory
namespace CS
noncomputable section

def Core := closure (interior (C a))
def coreSpec := C a ∩ {p : Point | p.1≤0}
lemma arm_center_y_zero {p : Point} (hp : p∈C a) (hx : 0≤p.1) : p.2=0 := by
  obtain ⟨hl,hu,hb,ht,hs⟩ := (center_iff apos).mp hp
  have he : gx p=0 := max_eq_left (by linarith)
  rw [he,zero_pow (by norm_num : (2:ℕ)≠0),zero_add] at hs
  have H := (sq_le_sq₀ apos.le (gy_nonneg p)).mp hs
  have heq : gy p=a := le_antisymm (gy_le p) H
  unfold gy at heq
  have h : 0<a-|p.2| := by
    by_contra! h
    rw [max_eq_left h] at heq
    linarith [apos]
  rw [max_eq_right h.le] at heq
  exact abs_eq_zero.mp (by linarith : |p.2|=0)

lemma arm_center {x : ℝ} (hx : 0≤x) (hx' : x≤2-a) : (x,0)∈C a := by
  apply (center_iff apos).mpr
  have gx0 : gx (x,0)=0 := max_eq_left (by dsimp; linarith)
  have gy0 : gy (x,0)=a := by simp [gy,max_eq_right apos.le]
  rw [centerSpec,gx0,gy0]
  norm_num [a] at *
  exact ⟨by linarith,hx'⟩

lemma interior_left {p : Point} (hp : p∈interior (C a)) : p.1≤0 := by
  by_contra! hx
  have hy : p.2=0 := arm_center_y_zero (interior_subset hp) hx.le
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  let q : Point := (p.1,ε/2)
  have hq : q∈Metric.ball p ε := by
    rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    dsimp [q]
    rw [hy,sub_self,abs_zero,sub_zero,abs_of_nonneg (by positivity)]
    exact max_lt (by linarith) (by linarith)
  have hqy := arm_center_y_zero (interior_subset (hball hq)) hx.le
  change ε/2=0 at hqy
  linarith

lemma core_subset : Core⊆coreSpec := closure_minimal
  (fun p hp=>⟨interior_subset hp,interior_left hp⟩)
  ((center_closed apos).inter (isClosed_le continuous_fst continuous_const))

def toward (p : Point) (t : ℝ) : Point := ((1-t)*p.1-t,(1-t)*p.2)
lemma toward_cont (p : Point) : Continuous (toward p) := by unfold toward; fun_prop
def strictSpec : Set Point := {p |
  -2+a<p.1 ∧ p.1<2-a ∧ -2+a<p.2 ∧ p.2<2-a ∧ a^2<gx p^2+gy p^2}
lemma strict_open : IsOpen strictSpec := by
  have hx : Continuous gx := continuous_const.max continuous_fst.neg
  have hy : Continuous gy := continuous_const.max (continuous_const.sub continuous_snd.abs)
  unfold strictSpec
  exact (isOpen_lt continuous_const continuous_fst).inter ((isOpen_lt continuous_fst continuous_const).inter
    ((isOpen_lt continuous_const continuous_snd).inter ((isOpen_lt continuous_snd continuous_const).inter
      (isOpen_lt continuous_const ((hx.pow 2).add (hy.pow 2))))))
lemma strict_to_interior : strictSpec⊆interior (C a) := interior_maximal
  (fun p hp=>(center_iff apos).mpr ⟨hp.1.le,hp.2.1.le,hp.2.2.1.le,hp.2.2.2.1.le,hp.2.2.2.2.le⟩) strict_open

lemma toward_strict {p : Point} (hp : p∈coreSpec) {t : ℝ} (ht : t∈Ioo 0 1) :
    toward p t∈strictSpec := by
  obtain ⟨hleft,hright,hbottom,htop,hgap⟩ := (center_iff apos).mp hp.1
  have t0 : 0<t := ht.1
  have t1 : 0<1-t := by linarith [ht.2]
  let q := toward p t
  have hqX : q.1=(1-t)*p.1-t := rfl
  have hqY : q.2=(1-t)*p.2 := rfl
  have hl : -2+a<q.1 := by rw [hqX]; nlinarith [mul_le_mul_of_nonneg_left hleft t1.le,show a=1/4 from rfl]
  have hu : q.1<2-a := by rw [hqX]; nlinarith [mul_le_mul_of_nonneg_left hright t1.le,show a=1/4 from rfl]
  have hb : -2+a<q.2 := by rw [hqY]; nlinarith [mul_le_mul_of_nonneg_left hbottom t1.le,show a=1/4 from rfl]
  have ht' : q.2<2-a := by rw [hqY]; nlinarith [mul_le_mul_of_nonneg_left htop t1.le,show a=1/4 from rfl]
  refine ⟨hl,hu,hb,ht',?_⟩
  have hp0 : p.1≤0 := hp.2
  have hyg : gy p≤gy q := max_le_max le_rfl (by
    have hg : |q.2|≤|p.2| := by rw [hqY,abs_mul,abs_of_nonneg t1.le]; exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
    linarith)
  have hysq := (sq_le_sq₀ (gy_nonneg p) (gy_nonneg q)).mpr hyg
  by_cases H : p.1≤ -1
  · have hq1 : q.1≤ -1 := by rw [hqX]; nlinarith [mul_le_mul_of_nonneg_left H t1.le]
    have hxg : 1≤gx q := (show 1≤ -q.1 by linarith).trans (le_max_right _ _)
    have hsq := (sq_le_sq₀ (by norm_num : (0:ℝ)≤1) (gx_nonneg q)).mpr hxg
    change a^2<gx q^2+gy q^2
    norm_num [a] at *
    nlinarith [sq_nonneg (gy q)]
  · have Hlt : -1<p.1 := lt_of_not_ge H
    have hq1 : q.1<p.1 := by rw [hqX]; nlinarith [mul_pos (show 0<1+p.1 by linarith) t0]
    have hxq : gx q= -q.1 := max_eq_right (by linarith)
    have hxp : gx p= -p.1 := max_eq_right (by linarith)
    have hxg : gx p<gx q := by rw [hxq,hxp]; linarith
    have hsq := (sq_lt_sq₀ (gx_nonneg p) (gx_nonneg q)).mpr hxg
    change a^2<gx q^2+gy q^2
    linarith

lemma spec_subset_core : coreSpec⊆Core := by
  intro p hp
  have hsub : toward p '' Ioo (0:ℝ) 1 ⊆ interior (C a) := by
    rintro _ ⟨t,ht,rfl⟩
    exact strict_to_interior (toward_strict hp ht)
  have h0 : (0:ℝ)∈closure (Ioo (0:ℝ) 1) := by rw [closure_Ioo (by norm_num : (0:ℝ)≠1)]; exact ⟨le_rfl,zero_le_one⟩
  have H := mem_closure_image (toward_cont p).continuousAt h0
  have H' := closure_mono hsub H
  simpa [Core,toward] using H'
theorem core_eq : Core=coreSpec := Subset.antisymm core_subset spec_subset_core

def Tendril := Icc (0:ℝ) (2-a) ×ˢ ({0}:Set ℝ)
theorem erosion_decomp : C a=Core∪Tendril := by
  apply Subset.antisymm
  · intro p hp
    by_cases h : p.1≤0
    · exact Or.inl (spec_subset_core ⟨hp,h⟩)
    · have hx : 0≤p.1 := (lt_of_not_ge h).le
      have hy := arm_center_y_zero hp hx
      exact Or.inr ⟨⟨hx,((center_iff apos).mp hp).2.1⟩,by simpa using hy⟩
  · rintro p (hp|hp)
    · exact (core_subset hp).1
    · have hy : p.2=0 := hp.2
      have H:=arm_center hp.1.1 hp.1.2
      have he : p=(p.1,0) := Prod.ext rfl hy
      rwa [←he] at H

lemma core_rect : rectangle (-2+a) (-a) (-2+a) (2-a)⊆Core := by
  intro p hp
  apply spec_subset_core
  have hxp : p.1≤ -a := hp.1.2
  have hx : p.1≤0 := by linarith [apos]
  refine ⟨(center_iff apos).mpr ⟨hp.1.1,by linarith, hp.2.1,hp.2.2,?_⟩,hx⟩
  have H : a≤gx p := (show a≤ -p.1 by linarith).trans (le_max_right _ _)
  have HS := (sq_le_sq₀ apos.le (gx_nonneg p)).mpr H
  nlinarith [sq_nonneg (gy p)]
lemma core_interior_nonempty : (interior (C a)).Nonempty := by
  refine ⟨(-1,0),strict_to_interior ?_⟩
  norm_num [strictSpec,gx,gy,a]
end
end CS
