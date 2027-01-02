import FirstLimit
namespace Langi
open Filter Set Topology
namespace Data
variable (D : Data)
lemma par_dir_smul {d : V} (hd : d≠0) (x : V) {r : ℝ} (hr : r≠0) :
    D.par x (r•d)=D.par x d/r := by
  apply D.par_proj (smul_ne_zero hr hd)
  have he : x-(D.par x d/r) • (r•d)=x-D.par x d • d := by rw [smul_smul,div_mul_cancel₀ _ hr]
  rw [he,dot_smul,D.par_res hd x,mul_zero]
lemma scaled_leg_inside {u v : V} (hu : D.F u=1) (hv : D.F v=1)
    (h : dot (D.g u) v=0) (h' : dot (D.g v) u=0)
    {lmb : ℝ} (hl : 0<lmb) : D.ba u (lmb•v) ∈ Ioo (0:ℝ) 1 := by
  have hd : lmb•v-u≠0 := by
    intro he
    have H := congrArg (dot (D.g u)) (sub_eq_zero.mp he)
    rw [dot_smul,h,mul_zero,D.self,hu] at H; norm_num at H
  apply D.ha_interior hd
  · rw [dot_sub,dot_smul,h,mul_zero,D.self,hu]; norm_num
  · rw [D.g_smul hl,dot_sub,dot_smul,D.self,hv,h',mul_one,sub_zero]
    exact hl
lemma ha_repr (b c : V) : D.ha b c=(1-D.ba b c)•b+D.ba b c•c := by
  unfold ha; rw [sub_smul,one_smul,smul_sub]; abel
lemma vanish_combo {u v : V} (hu : D.F u=1) (hv : D.F v=1)
    (h : dot (D.g u) v=0) (h' : dot (D.g v) u=0) {a b : ℝ}
    (hz : a•u+b•v=0) : a=0 ∧ b=0 := by
  have h1:=congrArg (dot (D.g u)) hz
  have h2:=congrArg (dot (D.g v)) hz
  rw [dot_add,dot_smul,dot_smul,D.self,hu,h,mul_one,mul_zero,add_zero,dot_zero] at h1
  rw [dot_add,dot_smul,dot_smul,D.self,hv,h',mul_one,mul_zero,zero_add,dot_zero] at h2
  exact ⟨h1,h2⟩
lemma combo_ne {u v : V} (hu : D.F u=1) (hv : D.F v=1)
    (h : dot (D.g u) v=0) (h' : dot (D.g v) u=0) {a b : ℝ}
    (hn : a≠0 ∨ b≠0) : a•u+b•v≠0 :=
  fun hz=>hn.elim (fun H=>H (D.vanish_combo hu hv h h' hz).1) (fun H=>H (D.vanish_combo hu hv h h' hz).2)
lemma second_limit {u v : V} (H : D.Billiard) (hu : D.F u=1) (hv : D.F v=1)
    (h : dot (D.g u) v=0) (h' : dot (D.g v) u=0) :
    ∃ q ∈ Icc (0:ℝ) 1, ∀ lmb : ℝ, 0<lmb →
      dot (D.g ((q*lmb)•u+(-(1-q))•v)) u=dot (D.g (D.ha u (lmb•v))) u ∧
      dot (D.g ((q*lmb)•u+(-(1-q))•v)) v= -dot (D.g (D.ha u (lmb•v))) v := by
  have nu := D.unit_ne hu
  have nv := D.unit_ne hv
  have nd := D.indep hu nv h
  let w : ℕ→V := fun n => eta n•u+v
  let p : ℕ→ℝ := fun n => D.par u (w n)
  have wn (n : ℕ) : w n≠0 := by
    simpa only [w,one_smul] using (D.combo_ne hu hv h h' (a:=eta n) (b:=1) (Or.inr one_ne_zero))
  have pp (n : ℕ) : 0<p n := by
    apply D.par_pos (wn n)
    simp only [w,dot_add,dot_smul,D.self,hu,h,mul_one,add_zero]
    exact eta_pos n
  have wl : Tendsto w atTop (𝓝 v) := by simpa [w] using (eta_lim.smul (tendsto_const_nhds (x:=u))).add (tendsto_const_nhds (x:=v))
  have pl : Tendsto p atTop (𝓝 0) := by
    simpa only [p,D.par_of_orth nv h] using D.par_tendsto nv (tendsto_const_nhds (x:=u)) wl
  let Q : ℕ→ℝ := fun n => eta n/(eta n+p n)
  have Qmem (n : ℕ) : Q n∈Icc (0:ℝ) 1 := ⟨(div_pos (eta_pos n) (add_pos (eta_pos n) (pp n))).le,
    (div_le_one (add_pos (eta_pos n) (pp n))).mpr (by linarith [pp n])⟩
  obtain ⟨q,hq,φ,hφ,hql⟩ := isCompact_Icc.tendsto_subseq Qmem
  have φl := hφ.tendsto_atTop
  refine ⟨q,hq,?_⟩
  intro lmb hl
  let B : ℕ→V := fun _ => u
  let C : ℕ→V := fun n => lmb • w (φ n)
  have BL : Tendsto B atTop (𝓝 u) := tendsto_const_nhds
  have CL : Tendsto C atTop (𝓝 (lmb•v)) := tendsto_const_nhds.smul (wl.comp φl)
  have detBC (n : ℕ) : det (B n) (C n)≠0 := by
    change det u (lmb•(eta (φ n)•u+v))≠0
    simp only [det_smul,det_add,det_self,mul_zero,zero_add]
    exact mul_ne_zero hl.ne' nd
  have cvn : lmb•v≠0 := smul_ne_zero hl.ne' nv
  have hd : lmb•v-u≠0 := by
    intro he
    have H' := congrArg (dot (D.g u)) (sub_eq_zero.mp he)
    simp [dot_smul,h,D.self,hu] at H'
  have Bc (n : ℕ) : D.bc (B n) (C n)=p (φ n)/lmb := D.par_dir_smul (wn _) u hl.ne'
  have Cb (n : ℕ) : D.cb (B n) (C n)=lmb*eta (φ n) := by
    change D.par (lmb•(eta (φ n)•u+v)) u=_
    rw [D.par_smul,D.par_add,D.par_smul,D.par_self nu,D.par_of_orth nu h']; ring
  have Bp : Tendsto (fun n => D.bc (B n) (C n)) atTop (𝓝 0) := by
    simpa only [Bc,zero_div,Function.comp_def] using (pl.comp φl).div_const lmb
  have Cp : Tendsto (fun n => D.cb (B n) (C n)) atTop (𝓝 0) := by
    simpa only [Cb,mul_zero,Function.comp_def] using (tendsto_const_nhds (x:=lmb)).mul (eta_lim.comp φl)
  have ai := D.scaled_leg_inside hu hv h h' hl
  have al := D.ba_tendsto hd BL CL
  have good : ∀ᶠ n in atTop,D.Good (B n) (C n) := by
    filter_upwards [al.eventually (Ioo_mem_nhds ai.1 ai.2),Bp.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)),Cp.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with n ha hb hc
    exact ⟨detBC n,ha,⟨by rw [Bc]; exact div_pos (pp _) hl,hb⟩,⟨by rw [Cb]; exact mul_pos hl (eta_pos _),hc⟩⟩
  have HaL := D.ha_tendsto hd BL CL
  have HbL : Tendsto (fun n => D.hb (B n) (C n)) atTop (𝓝 0) := by simpa only [hb,bc,zero_smul] using Bp.smul CL
  have HcL : Tendsto (fun n => D.hc (B n) (C n)) atTop (𝓝 0) := by simpa only [hc,cb,zero_smul] using Cp.smul BL
  have ha_ne : D.ha u (lmb•v)≠0 := by
    rw [D.ha_repr,smul_smul]
    exact D.combo_ne hu hv h h' (Or.inl (sub_ne_zero.mpr ai.2.ne'))
  have GaB : Tendsto (fun n => D.g (D.ha (B n) (C n)-D.hb (B n) (C n))) atTop (𝓝 (D.g (D.ha u (lmb•v)))) := by
    simpa only [Function.comp_def,sub_zero] using (D.g_cont_at (show D.ha u (lmb•v)-0≠0 by simpa using ha_ne)).tendsto.comp (HaL.sub HbL)
  have GaC : Tendsto (fun n => D.g (D.ha (B n) (C n)-D.hc (B n) (C n))) atTop (𝓝 (D.g (D.ha u (lmb•v)))) := by
    simpa only [Function.comp_def,sub_zero] using (D.g_cont_at (show D.ha u (lmb•v)-0≠0 by simpa using ha_ne)).tendsto.comp (HaL.sub HcL)
  let r : ℕ→V := fun n => (Q (φ n)*(lmb-p (φ n))) • u + (-(1-Q (φ n))) • v
  let r0 : V := (q*lmb)•u+(-(1-q))•v
  have rl : Tendsto r atTop (𝓝 r0) := by
    have h1 := hql.mul ((tendsto_const_nhds (x:=lmb)).sub (pl.comp φl))
    have h2 := ((tendsto_const_nhds (x:=(1:ℝ))).sub hql).neg
    simpa only [r,r0,Function.comp_def,sub_zero] using (h1.smul (tendsto_const_nhds (x:=u))).add (h2.smul (tendsto_const_nhds (x:=v)))
  have rn : r0≠0 := by
    apply D.combo_ne hu hv h h'
    by_cases hz : q=0
    · right; simp [hz]
    · left; exact mul_ne_zero hz hl.ne'
  have r_eq (n : ℕ) : D.hc (B n) (C n)-D.hb (B n) (C n)=(eta (φ n)+p (φ n))•r n := by
    rw [hc,hb,Cb,Bc]
    change (lmb*eta (φ n))•u-(p (φ n)/lmb)•(lmb•(eta (φ n)•u+v))=_
    rw [smul_smul,div_mul_cancel₀ _ hl.ne']
    unfold r Q
    have hh := (add_pos (eta_pos (φ n)) (pp (φ n))).ne'
    simp only [smul_add,smul_smul]
    have e1 : (eta (φ n)+p (φ n))*(eta (φ n)/(eta (φ n)+p (φ n))*(lmb-p (φ n))) = lmb*eta (φ n)-p (φ n)*eta (φ n) := by field_simp <;> ring
    have e2 : (eta (φ n)+p (φ n))*(-(1-eta (φ n)/(eta (φ n)+p (φ n)))) = -p (φ n) := by field_simp <;> ring
    rw [e1,e2,sub_smul,neg_smul]; abel
  have Gr : Tendsto (fun n => D.g (D.hc (B n) (C n)-D.hb (B n) (C n))) atTop (𝓝 (D.g r0)) := by
    have hlim := (D.g_cont_at rn).tendsto.comp rl
    apply hlim.congr'
    exact Eventually.of_forall fun n => by
      change D.g (r n) = D.g (D.hc (B n) (C n)-D.hb (B n) (C n))
      rw [r_eq,D.g_smul (add_pos (eta_pos _) (pp _))]
  have eq1L := (dot_lim GaC BL).sub (dot_lim Gr BL)
  have eq2L := (dot_lim GaB CL).add (dot_lim Gr CL)
  have eq1 : dot (D.g (D.ha u (lmb•v))) u-dot (D.g r0) u=0 := tendsto_nhds_unique eq1L (tendsto_const_nhds.congr' (by
    filter_upwards [good] with n hn
    have z := (H (B n) (C n) hn).2.2
    rw [←neg_sub (D.hc (B n) (C n)) (D.hb (B n) (C n)),D.g_neg,neg_dot,←sub_eq_add_neg] at z
    exact z.symm))
  have eq2 : dot (D.g (D.ha u (lmb•v))) (lmb•v)+dot (D.g r0) (lmb•v)=0 := tendsto_nhds_unique eq2L (tendsto_const_nhds.congr' (by
    filter_upwards [good] with n hn
    exact (H (B n) (C n) hn).2.1.symm))
  simp only [dot_smul] at eq2
  have E : lmb*(dot (D.g (D.ha u (lmb•v))) v+dot (D.g r0) v)=0 := by linarith only [eq2]
  exact ⟨by linarith, by linarith [ (mul_eq_zero.mp E).resolve_left hl.ne']⟩
end Data
end Langi
