import Dilation
open MeasureTheory Set
open scoped ENNReal NNReal
namespace Barza
noncomputable section

lemma slice_finite {w:Point→ℝ} (hw:Weight w) {a t:ℝ} (ha:0<a) (ht:0<t)
    (hh:Homogeneous w (a-2)) : lineMass (fun y=>w (1,y)) (Ioo 0 t)≠∞ := by
  let c:ℝ:=(min 1 (1/t))^a/a
  have hc:0<c:=div_pos (Real.rpow_pos_of_pos (lt_min zero_lt_one (one_div_pos.mpr ht)) _) ha
  have hD:=rectangle_domain (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1)
  have hlo:ENNReal.ofReal c * lineMass (fun y=>w (1,y)) (Ioo 0 t) ≤ mass w (rectangle 1 1) := by
    rw [←lineMass_mul c hc.le,homogeneous_mass_radial hD ha hh hw.1 (fun z hz=>(hw.2.1 z hz).le)]
    unfold lineMass
    refine (setLIntegral_mono' measurableSet_Ioo ?_).trans (lintegral_mono_set Ioo_subset_Ioi_self)
    intro s hs
    apply ENNReal.ofReal_le_ofReal
    have H:(min 1 (1/t))≤min 1 (1/s):=min_le_min_left _ (one_div_le_one_div_of_le hs.1 hs.2.le)
    have hp:0≤w (1,s):=(hw.2.1 (1,s) ⟨by norm_num,hs.1⟩).le
    rw [rho_rectangle zero_lt_one zero_lt_one hs.1]
    change c*w (1,s)≤w (1,s)*(min 1 (1/s))^a/a
    calc
      _ = w (1,s)*(min 1 (1/t))^a/a := by dsimp [c]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (le_min zero_le_one (one_div_nonneg.mpr ht.le)) H ha.le) hp) ha.le
  intro h
  rw [h,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne'] at hlo
  exact mass_finite_of_square hw.2.2 hD (top_le_iff.mp hlo)

lemma scale_ray_interval (G:ℝ→ℝ≥0∞) {x y:ℝ} (hx:0<x) (hy:0<y) :
    (∫⁻ t in Ioo 0 y,G t) = ∫⁻ s in Ioo 0 (y/x),G (s*x)*ENNReal.ofReal x := by
  have im:(fun s:ℝ=>s*x) '' Ioo 0 (y/x)=Ioo 0 y:=by
    ext t
    constructor
    · rintro ⟨s,hs,rfl⟩
      exact ⟨mul_pos hs.1 hx,(lt_div_iff₀ hx).mp hs.2⟩
    · intro ht
      refine ⟨t/x,⟨div_pos ht.1 hx,(div_lt_div_iff_of_pos_right hx).mpr ht.2⟩,div_mul_cancel₀ _ hx.ne'⟩
  have eq:=lintegral_image_eq_lintegral_abs_deriv_mul
    (f:=fun s=>s*x) (f':=fun _=>x) (s:=Ioo 0 (y/x)) measurableSet_Ioo
    (fun s _=>by simpa using ((hasDerivAt_id' s).mul_const x).hasDerivWithinAt (s:=Ioo 0 (y/x)))
    (fun _ _ _ _ e=>mul_right_cancel₀ hx.ne' e) G
  rw [im,abs_of_pos hx] at eq
  simpa only [mul_comm (ENNReal.ofReal x)] using eq

/-- The actual source height-one integral, before taking its quotient. -/
def heightMass (w:Point→ℝ) (a x:ℝ) : ℝ≥0∞ := lineMass (fun s=>s^(a-1)*slicePrimitive w (1/s)) (Ioo 0 x)

lemma rectangle_slice_mass {w:Point→ℝ} (hw:Weight w) {a x y:ℝ} (ha:0<a) (hx:0<x) (hy:0<y)
    (hh:Homogeneous w (a-2)) :
    mass w (rectangle x y)=lineMass (fun s=>s^(a-1)*slicePrimitive w (y/s)) (Ioo 0 x) := by
  unfold mass rectangle lineMass
  change (∫⁻ z in Ioo (0:ℝ) x ×ˢ Ioo 0 y,ENNReal.ofReal (w z) ∂(volume.prod volume))=_
  rw [setLIntegral_prod _ hw.1.ennreal_ofReal.aemeasurable]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro s hs
  have hs':0<s:=hs.1
  dsimp only
  rw [scale_ray_interval (fun t=>ENNReal.ofReal (w (s,t))) hs' hy]
  have he: (∫⁻ t in Ioo 0 (y/s),ENNReal.ofReal (w (s,t*s))*ENNReal.ofReal s) =
      lineMass (fun t=>s^(a-1)*w (1,t)) (Ioo 0 (y/s)) := by
    unfold lineMass
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro t ht
    have hQ:(1,t)∈Q:=⟨by norm_num,ht.1⟩
    dsimp only
    have H:=hh s hs' (1,t) hQ
    simp only [mul_one] at H
    rw [mul_comm s t] at H
    rw [H,←ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hs'.le _) (hw.2.1 _ hQ).le)]
    congr 1
    calc
      _ = (s^(a-2)*s^(1:ℝ))*w (1,t) :=by rw [Real.rpow_one]; ring
      _ = _ :=by rw [←Real.rpow_add hs',show a-2+1=a-1 by ring]
  rw [he,lineMass_mul _ (Real.rpow_nonneg hs'.le _),ENNReal.ofReal_mul (Real.rpow_nonneg hs'.le _)]
  unfold slicePrimitive primitive
  rw [ENNReal.ofReal_toReal (slice_finite hw ha (div_pos hy hs') hh)]

lemma height_mass_eq {w:Point→ℝ} (hw:Weight w) {a t:ℝ} (ha:0<a) (ht:0<t)
    (hh:Homogeneous w (a-2)) : heightMass w a t=mass w (rectangle t 1) :=
  (rectangle_slice_mass hw ha ht zero_lt_one hh).symm

def heightCriterion (u v:Point→ℝ) (a b p q:ℝ) : ℝ≥0∞ :=
  ⨆ t:Positive, ENNReal.ofReal ((heightMass u a t.val).toReal^(1/q)/(heightMass v b t.val).toReal^(1/p))

/-- Bârza's printed height-one expression Ã is exactly the rectangle
criterion A₂ under homogeneity and the source scaling relation. -/
theorem height_eq_rect {u v:Point→ℝ} (hu:Weight u) (hv:Weight v) {a b p q:ℝ}
    (ha:0<a) (hb:0<b) (hp:0<p) (hq:0<q) (scale:a/b=q/p)
    (huh:Homogeneous u (a-2)) (hvh:Homogeneous v (b-2)) : heightCriterion u v a b p q=A2 u v p q := by
  unfold heightCriterion A2
  apply le_antisymm
  · apply iSup_le
    intro t
    rw [height_mass_eq hu ha t.property huh,height_mass_eq hv hb t.property hvh]
    change ENNReal.ofReal (domainRatio u v p q (rectangle t.val 1))≤_
    exact (le_iSup (fun b:Positive=>ENNReal.ofReal (domainRatio u v p q (rectangle t.val b.val))) ⟨1,zero_lt_one⟩).trans
      (le_iSup (fun a:Positive=>⨆ b:Positive,ENNReal.ofReal (domainRatio u v p q (rectangle a.val b.val))) t)
  · apply iSup_le
    intro x
    apply iSup_le
    intro y
    have he:=ratio_height_one (x:=x.val) y.property hb hp hq scale
      (rect_mass_scale x.property y.property ha huh hu.1 (fun z hz=>(hu.2.1 z hz).le))
      (rect_mass_scale x.property y.property hb hvh hv.1 (fun z hz=>(hv.2.1 z hz).le))
    rw [he]
    have ht:0<x.val/y.val:=div_pos x.property y.property
    refine le_trans ?_ (le_iSup (fun t:Positive=>ENNReal.ofReal ((heightMass u a t.val).toReal^(1/q)/(heightMass v b t.val).toReal^(1/p))) ⟨_,ht⟩)
    change ENNReal.ofReal (domainRatio u v p q (rectangle (x.val/y.val) 1)) ≤
      ENNReal.ofReal ((heightMass u a (x.val/y.val)).toReal^(1/q)/(heightMass v b (x.val/y.val)).toReal^(1/p))
    rw [height_mass_eq hu ha ht huh,height_mass_eq hv hb ht hvh]
    exact le_rfl
end
end Barza
