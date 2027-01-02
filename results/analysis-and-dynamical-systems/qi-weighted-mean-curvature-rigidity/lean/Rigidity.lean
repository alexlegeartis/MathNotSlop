import Weight
import QiPoly
import Endpoints
import Mass
namespace Qi
open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable def polyC (p z : ℝ→ℝ) (x y : ℝ) : ℝ :=
  QiPoly.C (dm p z 0 x y) (dm p z 1 x y) (dm p z 2 x y) (dm p z 3 x y)
def ZeroC (p z : ℝ→ℝ) (a b : ℝ) : Prop :=
  ∀ x∈Ioo a b, ∀ y∈Ioo a b, x<y → 0 < dm p z 0 x y → polyC p z x y = 0
variable {p z : ℝ→ℝ} {a b x y : ℝ}
lemma dmD_right (hy : Good p z y) (k : ℕ) :
    HasDerivAt (dm p z k x) (p y*z y^k) y := by
  exact (hy k).sub_const (prim p z k x)
lemma dmD_left (hx : Good p z x) (k : ℕ) :
    HasDerivAt (fun v => dm p z k v y) ((-p x)*z x^k) x := by
  rw [neg_mul]
  exact (hx k).const_sub (prim p z k y)
lemma dm_pos (hp : Integrable p) (hn : ∀u, 0≤p u) (hx : Good p z x)
    (hpx : 0 < p x) (hxy : x<y) : 0 < dm p z 0 x y := by
  apply sub_pos.mpr
  apply QiScalar.mass_pos hxy ((P_mono (z:=z) hp hn).monotoneOn (Icc x y)) _ hpx
  simpa only [pow_zero,mul_one] using hx 0
lemma derivative_zero {f : ℝ→ℝ} {d x : ℝ}
    (h : HasDerivAt f d x) (h0 : ∀ᶠ u in 𝓝 x, f u = 0) : d = 0 := by
  have E : f =ᶠ[𝓝 x] (fun _ => 0) := h0
  have H := h.congr_of_eventuallyEq (f₁:=fun _ => 0) E.symm
  simpa using H.deriv.symm
variable {B : ℝ} (hp : Integrable p) (hz : Measurable z)
    (hB : 0≤B) (hb : ∀u, |z u|≤B)
include hp hz hB hb
lemma C_left_zero (hc : ZeroC p z a b)
    (hx : x∈Ioo a b) (hy : y∈Ioo a b) (hxy : x<y) (hm : 0<dm p z 0 x y) :
    ∀ᶠ u in 𝓝 x, polyC p z u y = 0 := by
  have hct : Continuous (fun u => dm p z 0 u y) :=
    continuous_const.sub (prim_cont hp hz hB hb 0)
  have he := hct.continuousAt.eventually (lt_mem_nhds hm)
  filter_upwards [Ioo_mem_nhds hx.1 hxy,he] with u hu hm'
  exact hc u ⟨hu.1,hu.2.trans hy.2⟩ y hy hu.2 hm'
lemma C_right_zero (hc : ZeroC p z a b)
    (hx : x∈Ioo a b) (hy : y∈Ioo a b) (hxy : x<y) (hm : 0<dm p z 0 x y) :
    ∀ᶠ u in 𝓝 y, polyC p z x u = 0 := by
  have hct : Continuous (dm p z 0 x) :=
    (prim_cont hp hz hB hb 0).sub continuous_const
  have he := hct.continuousAt.eventually (lt_mem_nhds hm)
  filter_upwards [Ioo_mem_nhds hxy hy.2,he] with u hu hm'
  exact hc x hx u ⟨hx.1.trans hu.1,hu.2⟩ hu.1 hm'
lemma endpoint_left (hc : ZeroC p z a b)
    (hx : x∈Ioo a b) (hy : y∈Ioo a b) (hxy : x<y) (hm : 0<dm p z 0 x y)
    (gx : Good p z x) (hpx : 0<p x) :
    QiPoly.E (dm p z 0 x y) (dm p z 1 x y) (dm p z 2 x y) (z x) = 0 := by
  have h0 := dmD_left (p:=p) (z:=z) (y:=y) gx 0
  rw [pow_zero,mul_one] at h0
  have H := QiPoly.dC (z:=z x) h0 (by simpa only [pow_one] using dmD_left (y:=y) gx 1)
    (dmD_left (y:=y) gx 2) (dmD_left (y:=y) gx 3)
  have Hd := derivative_zero (show HasDerivAt (fun u=>polyC p z u y) _ x from H)
    (C_left_zero hp hz hB hb hc hx hy hxy hm)
  have d0 := (mul_eq_zero.mp Hd).resolve_left (neg_ne_zero.mpr hpx.ne')
  have E := QiPoly.ident (dm p z 0 x y) (dm p z 1 x y) (dm p z 2 x y) (dm p z 3 x y) (z x)
  rw [d0,show QiPoly.C _ _ _ _ = 0 from hc x hx y hy hxy hm] at E
  simpa using E.symm
lemma endpoint_right (hc : ZeroC p z a b)
    (hx : x∈Ioo a b) (hy : y∈Ioo a b) (hxy : x<y) (hm : 0<dm p z 0 x y)
    (gy : Good p z y) (hpy : 0<p y) :
    QiPoly.E (dm p z 0 x y) (dm p z 1 x y) (dm p z 2 x y) (z y) = 0 := by
  have h0 := dmD_right (p:=p) (z:=z) (x:=x) gy 0
  rw [pow_zero,mul_one] at h0
  have H := QiPoly.dC (z:=z y) h0 (by simpa only [pow_one] using dmD_right (x:=x) gy 1)
    (dmD_right (x:=x) gy 2) (dmD_right (x:=x) gy 3)
  have Hd := derivative_zero (show HasDerivAt (polyC p z x) _ y from H)
    (C_right_zero hp hz hB hb hc hx hy hxy hm)
  have d0 := (mul_eq_zero.mp Hd).resolve_left hpy.ne'
  have E := QiPoly.ident (dm p z 0 x y) (dm p z 1 x y) (dm p z 2 x y) (dm p z 3 x y) (z y)
  rw [d0,show QiPoly.C _ _ _ _ = 0 from hc x hx y hy hxy hm] at E
  simpa using E.symm
lemma trapezoid (hc : ZeroC p z a b)
    (hx : x∈Ioo a b) (hy : y∈Ioo a b) (hxy : x<y) (hm : 0<dm p z 0 x y)
    (gx : Good p z x) (hpx : 0<p x) (gy : Good p z y) (hpy : 0<p y) :
    2*(prim p z 1 y-prim p z 1 x)=(prim p z 0 y-prim p z 0 x)*(z x+z y) := by
  have hL := endpoint_left hp hz hB hb hc hx hy hxy hm gx hpx
  have hR := endpoint_right hp hz hB hb hc hx hy hxy hm gy hpy
  have hct : Continuous (dm p z 0 x) :=
    (prim_cont hp hz hB hb 0).sub continuous_const
  have he := hct.continuousAt.eventually (lt_mem_nhds hm)
  have hEv : ∀ᶠ u in 𝓝 y, QiPoly.E (dm p z 0 x u) (dm p z 1 x u)
      (dm p z 2 x u) (z x)=0 := by
    filter_upwards [Ioo_mem_nhds hxy hy.2,he] with u hu hm'
    exact endpoint_left hp hz hB hb hc hx ⟨hx.1.trans hu.1,hu.2⟩ hu.1 hm' gx hpx
  have h0 := dmD_right (p:=p) (z:=z) (x:=x) gy 0
  rw [pow_zero,mul_one] at h0
  have hd := QiPoly.dE (z:=z y) h0 (by simpa only [pow_one] using dmD_right (x:=x) gy 1) (dmD_right (x:=x) gy 2) (z x)
  have Z := derivative_zero hd hEv
  have HH := QiPoly.mixed (dm p z 0 x y) (dm p z 1 x y) (dm p z 2 x y) (z x) (p y) (z y)
  rw [Z,mul_zero,hL,zero_sub] at HH
  have n0 : 3*p y ≠ 0 := by positivity
  have Hprod := neg_eq_zero.mp ((mul_eq_zero.mp HH.symm).resolve_left n0)
  unfold QiPoly.E at hL hR
  have Hsum := QiScalar.opposite hL hR Hprod
  unfold QiPoly.A at Hsum
  unfold dm at Hsum
  linarith
lemma affine_good (hn : ∀ u, 0≤p u) (hc : ZeroC p z a b) :
    ∃ c m : ℝ, ∀ u∈Ioo a b, Good p z u → 0<p u → z u=c+m*prim p z 0 u := by
  let S : Set ℝ := {u | u∈Ioo a b ∧ Good p z u ∧ 0<p u}
  have T : ∀ x∈S, ∀ y∈S, x<y →
      2*(prim p z 1 y-prim p z 1 x)=(prim p z 0 y-prim p z 0 x)*(z x+z y) := by
    intro x hx y hy hxy
    exact trapezoid hp hz hB hb hc hx.1 hy.1 hxy (dm_pos hp hn hx.2.1 hx.2.2 hxy)
      hx.2.1 hx.2.2 hy.2.1 hy.2.2
  by_cases H : ∃ x∈S, ∃ y∈S, prim p z 0 x < prim p z 0 y
  · obtain ⟨x,hx,y,hy,hxy⟩ := H
    obtain ⟨m,c,h⟩ := QiScalar.trap_mass T hx hy hxy
    exact ⟨c,m,fun u hu hg hp' => by rw [h u ⟨hu,hg,hp'⟩,add_comm]⟩
  by_cases hs : S.Nonempty
  · obtain ⟨v,hv⟩ := hs
    refine ⟨z v,0,?_⟩
    intro u hu hg hp'
    have hU : u∈S := ⟨hu,hg,hp'⟩
    have e : u=v := by
      rcases lt_trichotomy u v with h|h|h
      · exact False.elim (H ⟨u,hU,v,hv,sub_pos.mp (dm_pos hp hn hg hp' h)⟩)
      · exact h
      · exact False.elim (H ⟨v,hv,u,hU,sub_pos.mp (dm_pos hp hn hv.2.1 hv.2.2 h)⟩)
    simp [e]
  · exact ⟨0,0,fun u hu hg hp' => False.elim (hs ⟨u,hu,hg,hp'⟩)⟩
lemma affine_weight (hn : ∀u,0≤p u) (hc : ZeroC p z a b) :
    ∃ c m : ℝ, ∀ᵐ u ∂weight p a b, z u = c+m*(∫ v in a..u, p v) := by
  obtain ⟨c,m,H⟩ := affine_good hp hz hB hb hn hc
  refine ⟨c+m*prim p z 0 a,m,?_⟩
  unfold weight
  rw [ae_withDensity_iff' (hp.restrict (s:=Ioc a b)).aemeasurable.ennreal_ofReal,
    ae_restrict_iff' measurableSet_Ioc]
  have hne : ∀ᵐ u : ℝ ∂volume, u≠b := by simp [ae_iff]
  filter_upwards [good_ae hp hz hB hb,hne] with u hu hub hi hpu
  have hpos : 0 < p u := lt_of_le_of_ne (hn u) (Ne.symm (fun E => hpu (by simp [E])))
  have he := H u ⟨hi.1,lt_of_le_of_ne hi.2 hub⟩ hu hpos
  rw [← mass_eq (z:=z) hp a u]
  unfold dm
  rw [he]
  ring
end Qi
