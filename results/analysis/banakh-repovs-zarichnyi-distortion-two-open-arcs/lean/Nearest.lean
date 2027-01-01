import Span
open scoped NNReal ENNReal
open Set Metric Filter Topology
namespace BRZ
noncomputable section
variable {X:Type*} [MetricSpace X] {f:ℝ→X}

/-- At a nearest point, both small shifts stay in the compact arc. The
GP₁ condition forces at least one of the shifted parameters to remain nearest. -/
lemma nearest_step (h:Control f) (hgp:GP1 X) {a b:ℝ}
    (ha:0<a) (hab:a<b) (hb:b<1) {x:X} (hx:x∈good f a b)
    (hD:0<radius f a b x) {t:ℝ} (ht:t∈nearest f a b x) {s:ℝ}
    (hs: s∈Ioo (radius f a b x/(2*h.ell)) (radius f a b x/(h.L:ℝ))) :
    t-s∈nearest f a b x ∨ t+s∈nearest f a b x := by
  let D := radius f a b x
  have htI : t∈Icc a b := ht.1
  have htD : dist x (f t)=D := ht.2
  have hxs : 2*D<dist x (f a) ∧ 2*D<dist x (f b) := hx
  have hspos : 0<s := (div_pos hD (mul_pos (by norm_num : (0:ℝ)<2) h.ellpos)).trans hs.1
  have hL : 0<(h.L:ℝ):=h.Lpos
  have hLt : (h.L:ℝ)*s<D := by
    have H := (lt_div_iff₀ hL).mp hs.2
    simpa [mul_comm] using H
  have hta : D<(h.L:ℝ)*(t-a) := by
    have H1:=dist_triangle x (f t) (f a)
    have H2:=h.upper t (subarc_inside ha hb htI) a ⟨ha,hab.trans hb⟩
    rw [htD] at H1
    rw [abs_of_nonneg (sub_nonneg.mpr htI.1)] at H2
    linarith [hxs.1]
  have htb : D<(h.L:ℝ)*(b-t) := by
    have H1:=dist_triangle x (f t) (f b)
    have H2:=h.upper t (subarc_inside ha hb htI) b ⟨ha.trans hab,hb⟩
    rw [htD] at H1
    rw [abs_of_nonpos (sub_nonpos.mpr htI.2)] at H2
    linarith [hxs.2]
  have hslt : s<t-a := lt_of_mul_lt_mul_left (hLt.trans hta) hL.le
  have hsrt : s<b-t := lt_of_mul_lt_mul_left (hLt.trans htb) hL.le
  have hyI : t-s∈Icc a b := ⟨by linarith, by linarith [htI.2]⟩
  have hzI : t+s∈Icc a b := ⟨by linarith [htI.1], by linarith⟩
  have hy : dist (f (t-s)) (f t)≤D := by
    have H:=h.upper (t-s) (subarc_inside ha hb hyI) t (subarc_inside ha hb htI)
    rw [show t-s-t = -s by ring,abs_neg,abs_of_pos hspos] at H
    exact H.trans hLt.le
  have hz : dist (f (t+s)) (f t)≤D := by
    have H:=h.upper (t+s) (subarc_inside ha hb hzI) t (subarc_inside ha hb htI)
    rw [show t+s-t=s by ring,abs_of_pos hspos] at H
    exact H.trans hLt.le
  have hpair : D<dist (f (t-s)) (f (t+s)) := by
    have H:=h.lower (t-s) (subarc_inside ha hb hyI) (t+s) (subarc_inside ha hb hzI)
    rw [show t-s-(t+s)=-(2*s) by ring,abs_neg,abs_of_pos (by positivity : 0<2*s)] at H
    have Hs := (div_lt_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) h.ellpos)).mp hs.1
    exact (show D<h.ell*(2*s) by linarith only [Hs]).trans_le H
  rcases hgp (f t) x (f (t-s)) (f (t+s)) D htD.le hy hz with hxy|hxz|hyz
  · exact Or.inl ⟨hyI,le_antisymm hxy (radius_le hyI)⟩
  · exact Or.inr ⟨hzI,le_antisymm hxz (radius_le hzI)⟩
  · exact (not_le_of_gt hpair hyz).elim

lemma nearest_span (h:Control f) (hgp:GP1 X) {a b:ℝ}
    (ha:0<a) (hab:a<b) (hb:b<1) {x:X} (hx:x∈good f a b)
    (hD:0<radius f a b x) :
    2*(radius f a b x/(h.L:ℝ))≤sSup (nearest f a b x)-sInf (nearest f a b x) := by
  have hup : 0<radius f a b x/(2*h.ell) := div_pos hD (mul_pos (by norm_num : (0:ℝ)<2) h.ellpos)
  have huv : radius f a b x/(2*h.ell)<radius f a b x/(h.L:ℝ) :=
    div_lt_div_of_pos_left hD h.Lpos h.ratio
  exact span_ge_two _ (nearest_compact h ha hb x) (nearest_nonempty h ha hab.le hb x)
    hup.le huv (fun t ht s hs=>nearest_step h hgp ha hab hb hx hD ht hs)

lemma nearest_pair (h:Control f) (hgp:GP1 X) {a b:ℝ}
    (ha:0<a) (hab:a<b) (hb:b<1) {x:X} (hx:x∈good f a b)
    (hD:0<radius f a b x) :
    ∃ y∈arc f a b, ∃ z∈arc f a b,
      dist x y=radius f a b x ∧ dist x z=radius f a b x ∧ radius f a b x<dist y z := by
  let K := nearest f a b x
  let m := sInf K
  let M := sSup K
  have hK:IsCompact K := nearest_compact h ha hb x
  have hn:K.Nonempty := nearest_nonempty h ha hab.le hb x
  have hm:m∈K := hK.sInf_mem hn
  have hM:M∈K := hK.sSup_mem hn
  have hmI : m∈Icc a b:=hm.1
  have hMI : M∈Icc a b:=hM.1
  have hle : m≤M := csInf_le hK.bddBelow hM
  have hspan : 2*(radius f a b x/(h.L:ℝ))≤M-m := nearest_span h hgp ha hab hb hx hD
  have hlow:=h.lower m (subarc_inside ha hb hmI) M (subarc_inside ha hb hMI)
  rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hlow
  have hstrict : radius f a b x<h.ell*(2*(radius f a b x/(h.L:ℝ))) := by
    calc
      _ = (h.L:ℝ)*(radius f a b x/(h.L:ℝ))  := by field_simp [h.Lpos.ne']
      _ < (2*h.ell)*(radius f a b x/(h.L:ℝ)) := mul_lt_mul_of_pos_right h.ratio (div_pos hD h.Lpos)
      _ = _ := by ring
  have hcomp := mul_le_mul_of_nonneg_left hspan h.ellpos.le
  have hfar : radius f a b x<dist (f m) (f M) := hstrict.trans_le (hcomp.trans (by linarith [hlow]))
  exact ⟨f m,⟨m,hmI,rfl⟩,f M,⟨M,hMI,rfl⟩,hm.2,hM.2,hfar⟩

end
end BRZ
