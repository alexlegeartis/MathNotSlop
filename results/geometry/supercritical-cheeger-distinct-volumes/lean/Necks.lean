import Base
import Mathlib.Analysis.Real.Pi.Bounds
open Set Filter Topology MeasureTheory
namespace CS
noncomputable section

def flatten (p : Point) : Point := (p.1,0)
lemma center_flat {r : ℝ} (hr : 0<r) {p : Point} (hp : p∈C r) {y : ℝ} (hy : |y|≤|p.2|) :
    (p.1,y)∈C r := by
  obtain ⟨hl,ht,hb,hu,hs⟩ := (center_iff hr).mp hp
  have H : |p.2|≤2-r := abs_le.mpr ⟨by linarith,hu⟩
  obtain ⟨h1,h2⟩ := abs_le.mp (hy.trans H)
  have hg : gy p≤gy (p.1,y) := max_le_max le_rfl (by dsimp; linarith)
  have hsq := (sq_le_sq₀ (gy_nonneg p) (gy_nonneg (p.1,y))).mpr hg
  apply (center_iff hr).mpr
  refine ⟨hl,ht,by dsimp; linarith,by dsimp; linarith,?_⟩
  have he : gx (p.1,y)=gx p := rfl
  rw [he]; linarith
lemma flatten_mem {r : ℝ} (hr : 0<r) {p : Point} (hp : p∈C r) : flatten p∈C r :=
  center_flat hr hp (by simp)

theorem flatten_join {r : ℝ} (hr : 0<r) {p : Point} (hp : p∈C r) :
    JoinedIn (C r) p (flatten p) := by
  let f : ℝ→Point := fun t=>(p.1,(1-t)*p.2)
  have hc : Continuous f := by dsimp [f]; fun_prop
  apply JoinedIn.ofLine hc.continuousOn (by simp [f]) (by simp [f,flatten])
  rintro _ ⟨t,ht,rfl⟩
  have h0 : 0≤1-t := by linarith [ht.2]
  have h1 : 1-t≤1 := by linarith [ht.1]
  apply center_flat hr hp
  rw [abs_mul,abs_of_nonneg h0]
  exact mul_le_of_le_one_left (abs_nonneg _) h1

lemma axis_interp {r x y : ℝ} (hr : 0<r) (hx : (x,0)∈C r) (hy : (y,0)∈C r)
    {t : ℝ} (ht : t∈Icc 0 1) : ((1-t)*x+t*y,0)∈C r := by
  obtain ⟨hxl,hxu,hxb,hxt,hxs⟩ := (center_iff hr).mp hx
  obtain ⟨hyl,hyu,hyb,hyt,hys⟩ := (center_iff hr).mp hy
  let z := (1-t)*x+t*y
  have t0 : 0≤t := ht.1
  have t1 : 0≤1-t := by linarith [ht.2]
  have hzlo : -2+r≤z := by dsimp [z]; nlinarith [mul_le_mul_of_nonneg_left hxl t1,mul_le_mul_of_nonneg_left hyl t0]
  have hzhi : z≤2-r := by dsimp [z]; nlinarith [mul_le_mul_of_nonneg_left hxu t1,mul_le_mul_of_nonneg_left hyu t0]
  apply (center_iff hr).mpr
  refine ⟨hzlo,hzhi,hxb,hxt,?_⟩
  have H (w : ℝ) (hw : z≤w) (h : r^2≤gx (w,0)^2+gy (w,0)^2) :
      r^2≤gx (z,0)^2+gy (z,0)^2 := by
    have hg : gx (w,0)≤gx (z,0) := max_le_max le_rfl (by dsimp; linarith)
    have hsq := (sq_le_sq₀ (gx_nonneg (w,0)) (gx_nonneg (z,0))).mpr hg
    have he : gy (z,0)=gy (w,0) := rfl
    change r^2≤gx (z,0)^2+gy (z,0)^2
    rw [he]; linarith
  by_cases hxy : x≤y
  · exact H y (by dsimp [z]; nlinarith [mul_le_mul_of_nonneg_left hxy t1]) hys
  · exact H x (by dsimp [z]; nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge hxy) t0]) hxs

theorem axis_join {r x y : ℝ} (hr : 0<r) (hx : (x,0)∈C r) (hy : (y,0)∈C r) :
    JoinedIn (C r) (x,0) (y,0) := by
  let f : ℝ→Point := fun t=>((1-t)*x+t*y,0)
  have hc : Continuous f := by dsimp [f]; fun_prop
  apply JoinedIn.ofLine hc.continuousOn (by simp [f]) (by simp [f])
  rintro _ ⟨t,ht,rfl⟩
  exact axis_interp hr hx hy ht

theorem no_necks : NoNeck Ω := by
  intro r hr p hp q hq
  exact (flatten_join hr hp).trans ((axis_join hr (flatten_mem hr hp) (flatten_mem hr hq)).trans (flatten_join hr hq).symm)

lemma unit_center : (-1,0)∈C 1 := by
  apply (center_iff (by norm_num)).mpr
  norm_num [centerSpec,gx,gy,a]
lemma radius_bound {r : ℝ} (hr : 0<r) {p : Point} (hp : p∈C r) : r≤1+a^2/4 := by
  obtain ⟨hl,hu,hb,ht,hs⟩ := (center_iff hr).mp hp
  by_cases hh : r≤1
  · nlinarith [sq_nonneg a]
  have hr1 : 1<r := lt_of_not_ge hh
  have hx : p.1<0 := by
    by_contra! h
    have he : gx p=0 := max_eq_left (by linarith)
    rw [he] at hs
    have H := (sq_le_sq₀ (gy_nonneg p) apos.le).mpr (gy_le p)
    norm_num [a] at H
    nlinarith
  have he : gx p= -p.1 := max_eq_right (by linarith)
  have hx2 : gx p≤2-r := by rw [he]; linarith
  have h2r : 0≤2-r := (gx_nonneg p).trans hx2
  have hh1 := (sq_le_sq₀ (gx_nonneg p) h2r).mpr hx2
  have hh2 := (sq_le_sq₀ (gy_nonneg p) apos.le).mpr (gy_le p)
  nlinarith

lemma R_bounds : 1≤R Ω ∧ R Ω≤1+a^2/4 := by
  have hne : {r : ℝ | 0<r ∧ (Center Ω r).Nonempty}.Nonempty := ⟨1,by norm_num; exact ⟨_,unit_center⟩⟩
  have hb : BddAbove {r : ℝ | 0<r ∧ (Center Ω r).Nonempty} := by
    refine ⟨1+a^2/4,?_⟩
    rintro r ⟨hr,p,hp⟩; exact radius_bound hr hp
  refine ⟨le_csSup hb ⟨by norm_num,⟨_,unit_center⟩⟩,?_⟩
  apply csSup_le hne
  rintro r ⟨hr,p,hp⟩
  exact radius_bound hr hp
lemma radius_gt_a : a<R Ω := by have H := R_bounds.1; norm_num [a] at *; linarith
lemma inball_area_lt : Real.pi*(R Ω)^2<21/4 := by
  have ⟨hR,hR'⟩ := R_bounds
  have hs : (R Ω)^2≤(65/64:ℝ)^2 := (sq_le_sq₀ (by linarith) (by norm_num)).mpr (by norm_num [a] at hR'; exact hR')
  have H := mul_le_mul_of_nonneg_left hs Real.pi_pos.le
  have HP := mul_lt_mul_of_pos_right Real.pi_lt_four (show 0<(65/64:ℝ)^2 by norm_num)
  nlinarith

end
end CS
