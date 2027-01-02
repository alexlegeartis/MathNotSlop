import Triangle
import Mathlib.Analysis.SpecificLimits.Basic
namespace Langi
open Filter Set Topology
noncomputable def eta (n : ℕ) : ℝ := 1 / ((n:ℝ)+2)
lemma eta_pos (n : ℕ) : 0<eta n := by unfold eta; positivity
lemma eta_lt (n : ℕ) : eta n<1 := by unfold eta; rw [div_lt_one (by positivity)]; linarith
lemma eta_lim : Tendsto eta atTop (𝓝 0) := by
  unfold eta
  simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (2:ℝ) tendsto_natCast_atTop_atTop)
lemma dot_lim {x y : V} {a b : ℕ→V} (ha : Tendsto a atTop (𝓝 x)) (hb : Tendsto b atTop (𝓝 y)) :
    Tendsto (fun n => dot (a n) (b n)) atTop (𝓝 (dot x y)) := by
  unfold dot; exact (ha.fst_nhds.mul hb.fst_nhds).add (ha.snd_nhds.mul hb.snd_nhds)
lemma det_ne_zero_right {u w : V} (h : det u w≠0) : w≠0 := by intro hw; simp [hw,det] at h
lemma det_ne_zero_left {u w : V} (h : det u w≠0) : u≠0 := by intro hu; simp [hu,det] at h
namespace Data
variable (D : Data)
lemma par_lt_one {u v : V} (hu : D.F u=1) (hv : D.F v=1)
    (h : dot (D.g u) v=0) (hp : 0<D.par v u) : D.par v u<1 := by
  have hn := D.indep hu (D.unit_ne hv) h
  let α := D.par v u
  let w := v-α•u
  have hw : w≠0 := det_ne_zero_right (by
    change det u (v-α•u) ≠ 0
    simpa using hn)
  have ho : dot (D.g w) u=0 := D.par_res (D.unit_ne hu) v
  have hwle : D.F w≤1 := by
    have H := D.le w v
    have he : v=w+α•u := by unfold w; abel
    rw [he,dot_add,D.self,dot_smul,ho,mul_zero,add_zero] at H
    rw [←he,hv] at H
    exact H
  have hα : dot (D.g (-u)) w=α := by
    unfold w
    rw [D.g_neg,neg_dot,dot_sub,h,dot_smul,D.self,hu,mul_one]; ring
  have hle : α≤D.F w := hα ▸ D.le (-u) w
  by_contra! hge
  have hw1 : D.F w=1 := by change 1≤α at hge; linarith
  have ha1 : α=1 := by change 1≤α at hge; linarith
  have hneq : -u≠w := by
    intro he
    have H : det u w=det u v := by simp [w]
    rw [←he,show -u=(-1:ℝ)•u by simp,det_smul,det_self,mul_zero] at H
    exact hn H.symm
  have H := D.strict_support (show D.F (-u)=1 by rw [D.neg,hu]) hw1 hneq
  rw [hα,ha1] at H
  linarith
lemma leg_inside {u v : V} (hu : D.F u=1) (hv : D.F v=1)
    (h : dot (D.g u) v=0) : D.ba u v ∈ Ioo (0:ℝ) 1 := by
  have hne : u≠v := by intro he; rw [←he,D.self,hu] at h; norm_num at h
  apply D.ha_interior (sub_ne_zero.mpr hne.symm)
  · rw [dot_sub,h,D.self,hu]; norm_num
  · rw [dot_sub,D.self,hv]; exact sub_pos.mpr (D.strict_support hv hu hne.symm)
lemma ha_det {u v : V} (h : det u v≠0) (hi : 0<D.ba u v) : det u (D.ha u v)≠0 := by
  unfold ha
  simp only [det_add,det_smul,det_sub,det_self,sub_zero,zero_add]
  exact mul_ne_zero hi.ne' h
lemma first_limit {u v : V} (H : D.Billiard) (hu : D.F u=1) (hv : D.F v=1)
    (h : dot (D.g u) v=0) (hp : 0<D.par v u) : False := by
  have nu := D.unit_ne hu
  have nv := D.unit_ne hv
  have nd := D.indep hu nv h
  have hne : v-u≠0 := by intro he; have he' := sub_eq_zero.mp he; rw [he',det_self] at nd; exact nd rfl
  have hi := D.leg_inside hu hv h
  have αi : D.par v u∈Ioo (0:ℝ) 1 := ⟨hp,D.par_lt_one hu hv h hp⟩
  let b : ℕ→V := fun n => u+eta n • v
  let c : ℕ→V := fun _ => v
  have b_lim : Tendsto b atTop (𝓝 u) := by
    simpa [b] using tendsto_const_nhds.add (eta_lim.smul (tendsto_const_nhds (x:=v)))
  have c_lim : Tendsto c atTop (𝓝 v) := tendsto_const_nhds
  have detb (n : ℕ) : det (b n) (c n)≠0 := by
    change det (u+eta n•v) v≠0
    have E : det (u+eta n • v) v=det u v := by simp [det]; ring
    rw [E]; exact nd
  have pbc (n : ℕ) : D.bc (b n) (c n)=eta n := by
    unfold bc b c
    rw [D.par_add,D.par_of_orth nv h,D.par_smul,D.par_self nv]; ring
  have plim : Tendsto (fun n => D.cb (b n) (c n)) atTop (𝓝 (D.par v u)) :=
    D.par_tendsto nu c_lim b_lim
  have alim := D.ba_tendsto hne b_lim c_lim
  have good : ∀ᶠ n in atTop, D.Good (b n) (c n) := by
    filter_upwards [alim.eventually (Ioo_mem_nhds hi.1 hi.2),plim.eventually (Ioo_mem_nhds αi.1 αi.2)] with n ha hc
    exact ⟨detb n,ha,by rw [pbc]; exact ⟨eta_pos n,eta_lt n⟩,hc⟩
  have haL := D.ha_tendsto hne b_lim c_lim
  have hbL : Tendsto (fun n => D.hb (b n) (c n)) atTop (𝓝 0) := by
    simp only [hb,pbc,c]
    simpa using eta_lim.smul (tendsto_const_nhds (x:=v))
  have hcL : Tendsto (fun n => D.hc (b n) (c n)) atTop (𝓝 (D.par v u • u)) :=
    plim.smul b_lim
  have ha_ne := det_ne_zero_right (D.ha_det nd hi.1)
  have hc_ne : D.par v u • u≠0 := smul_ne_zero hp.ne' nu
  have gaL : Tendsto (fun n => D.g (D.ha (b n) (c n)-D.hb (b n) (c n))) atTop (𝓝 (D.g (D.ha u v))) := by simpa only [sub_zero,Function.comp_def] using (D.g_cont_at (show D.ha u v-0≠0 by simpa using ha_ne)).tendsto.comp (haL.sub hbL)
  have gcL : Tendsto (fun n => D.g (D.hc (b n) (c n)-D.hb (b n) (c n))) atTop (𝓝 (D.g u)) := by
    have hlim := (D.g_cont_at (show D.par v u•u-0≠0 by simpa using hc_ne)).tendsto.comp (hcL.sub hbL)
    simpa only [sub_zero,D.g_smul hp,Function.comp_def] using hlim
  have eqL := (dot_lim gaL c_lim).add (dot_lim gcL c_lim)
  have hh : dot (D.g (D.ha u v)) v+dot (D.g u) v=0 :=
    tendsto_nhds_unique eqL (tendsto_const_nhds.congr' (by filter_upwards [good] with n hn; exact (H (b n) (c n) hn).2.1.symm))
  rw [h,add_zero] at hh
  obtain ⟨r,hr⟩ := D.orth_ray nu nv h hh
  have nz := D.ha_det nd hi.1
  rw [hr,det_smul,det_self,mul_zero] at nz
  exact nz rfl
lemma sym_orth_unit (H : D.Billiard) {u v : V} (hu : D.F u=1) (hv : D.F v=1)
    (h : dot (D.g u) v=0) : dot (D.g v) u=0 := by
  have hp : D.par v u=0 := by
    rcases lt_trichotomy (D.par v u) 0 with hn|hz|hp
    · exact False.elim (D.first_limit H hu (show D.F (-v)=1 by rw [D.neg,hv])
        (by rw [dot_neg,h,neg_zero]) (by rw [D.par_neg]; exact neg_pos.mpr hn))
    · exact hz
    · exact False.elim (D.first_limit H hu hv h hp)
  have z := D.par_res (D.unit_ne hu) v
  simpa [hp] using z
end Data
end Langi
