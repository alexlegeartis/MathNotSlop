import Completion
open MeasureTheory Set
open scoped ENNReal NNReal
namespace Barza
noncomputable section

lemma positiveLine_ne_zero : positiveLine≠0 := by
  intro h
  have H := (Measure.restrict_eq_zero (μ:=(volume:Measure ℝ)) (s:=Ioi (0:ℝ))).mp h
  rw [Real.volume_Ioi] at H
  norm_num at H

/-- Scaling on the positive line preserves Lebesgue null sets. -/
lemma scale_ae_positive {P:ℝ→Prop} {c:ℝ} (hc:0<c) (h:∀ᵐ t ∂positiveLine,P t) :
    ∀ᵐ t ∂positiveLine,P (t*c) := by
  have h0:∀ᵐ t ∂(volume:Measure ℝ),t∈Ioi 0 → P t := (ae_restrict_iff' measurableSet_Ioi).mp h
  have hmap:Measure.QuasiMeasurePreserving (fun t:ℝ=>t*c) volume volume := by
    refine ⟨measurable_id.mul_const c,?_⟩
    rw [show (fun t:ℝ=>t*c)=(fun t:ℝ=>c*t) by funext t; ring,Real.map_volume_mul_left hc.ne']
    exact Measure.smul_absolutelyContinuous
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  filter_upwards [hmap.ae h0] with t ht ht'
  exact ht (mul_pos ht' hc)

lemma q_ae_prod {w g:Point→ℝ} (h:w=ᵐ[volume.restrict Q]g) :
    ∀ᵐ x ∂positiveLine,∀ᵐ y ∂positiveLine,w (x,y)=g (x,y) := by
  change w =ᵐ[((volume:Measure ℝ).prod volume).restrict (Ioi 0 ×ˢ Ioi 0)] g at h
  rw [←Measure.prod_restrict] at h
  exact Measure.ae_ae_of_ae_prod h

/-- An angular profile which is Borel everywhere, agrees with the original
Lebesgue-measurable homogeneous slice a.e., and is strictly positive. -/
def patchedProfile (g:Point→ℝ) (x α t:ℝ) : ℝ :=
  if 0<g (x,t*x)/x^α then g (x,t*x)/x^α else 1

def homogeneousRep (h:ℝ→ℝ) (α:ℝ) (z:Point) : ℝ := by
  classical
  exact if z∈Q then Real.exp (Real.log z.1*α)*h (z.2/z.1) else 1

lemma patchedProfile_meas {g:Point→ℝ} (hg:Measurable g) (x α:ℝ) : Measurable (patchedProfile g x α) := by
  unfold patchedProfile
  have H:Measurable (fun t:ℝ=>g (x,t*x)/x^α) := (hg.comp (measurable_const.prodMk (measurable_id.mul_const x))).div_const _
  exact Measurable.ite (measurableSet_lt measurable_const H) H measurable_const
lemma patchedProfile_pos (g:Point→ℝ) (x α t:ℝ) : 0<patchedProfile g x α t := by
  unfold patchedProfile; split <;> positivity
lemma homogeneousRep_meas {h:ℝ→ℝ} (hh:Measurable h) (α:ℝ) : Measurable (homogeneousRep h α) := by
  unfold homogeneousRep
  exact Measurable.ite measurable_Q ((Real.measurable_exp.comp ((Real.measurable_log.comp measurable_fst).mul_const α)).mul (hh.comp (measurable_snd.div measurable_fst))) measurable_const
lemma homogeneousRep_pos {h:ℝ→ℝ} (hh:∀ t,0<h t) (α:ℝ) (z:Point) : 0<homogeneousRep h α z := by
  unfold homogeneousRep; split
  · exact mul_pos (Real.exp_pos _) (hh _)
  · exact zero_lt_one
lemma homogeneousRep_formula (h:ℝ→ℝ) (α:ℝ) {z:Point} (hz:z∈Q) : homogeneousRep h α z=z.1^α*h (z.2/z.1) := by
  unfold homogeneousRep
  rw [if_pos hz,Real.rpow_def_of_pos hz.1]
lemma homogeneousRep_homogeneous (h:ℝ→ℝ) (α:ℝ) : Homogeneous (homogeneousRep h α) α := by
  intro c hc z hz
  have hQ:(c*z.1,c*z.2)∈Q:=⟨mul_pos hc hz.1,mul_pos hc hz.2⟩
  rw [homogeneousRep_formula _ _ hQ,homogeneousRep_formula _ _ hz]
  change (c*z.1)^α*h ((c*z.2)/(c*z.1))=c^α*(z.1^α*h (z.2/z.1))
  rw [Real.mul_rpow hc.le hz.1.le,show c*z.2/(c*z.1)=z.2/z.1 by field_simp [hc.ne',((show 0<z.1 from hz.1).ne')]]
  ring

lemma homogeneous_at_slope {w:Point→ℝ} {α x y:ℝ} (hh:Homogeneous w α) (hx:0<x) (hy:0<y) :
    w (x,y)=x^α*w (1,y/x) := by
  have H:=hh x hx (1,y/x) ⟨by norm_num,div_pos hy hx⟩
  simp only [mul_one] at H
  rwa [mul_div_cancel₀ _ hx.ne'] at H

/-- Lebesgue-measurable locally integrable homogeneous weights admit a Borel
homogeneous representative which preserves angular primitives. -/
theorem homogeneous_borel_rep {w:Point→ℝ} {α:ℝ} (hl:LocallyIntegrableOn w closedQ)
    (hp:∀ᵐ z ∂volume.restrict Q,0<w z) (hh:Homogeneous w α) :
    ∃ g:Point→ℝ, Weight g ∧ Homogeneous g α ∧ w=ᵐ[volume.restrict Q]g ∧ slicePrimitive w=slicePrimitive g := by
  have hQsub:Q⊆closedQ:=fun z hz=>⟨(show 0<z.1 from hz.1).le,(show 0<z.2 from hz.2).le⟩
  let hw: AEMeasurable w (volume.restrict Q):=(hl.mono_set hQsub).aestronglyMeasurable.aemeasurable
  let w0:=hw.mk w
  have hw0:Measurable w0:=hw.measurable_mk
  have hsect:=q_ae_prod hw.ae_eq_mk
  have hpossect:∀ᵐ x ∂positiveLine,∀ᵐ y ∂positiveLine,0<w (x,y) := by
    change ∀ᵐ z ∂((volume:Measure ℝ).prod volume).restrict (Ioi 0 ×ˢ Ioi 0),0<w z at hp
    rw [←Measure.prod_restrict] at hp
    exact Measure.ae_ae_of_ae_prod hp
  letI : (ae positiveLine).NeBot := ae_neBot.mpr positiveLine_ne_zero
  obtain ⟨x,⟨hx,hxs⟩,hxpos⟩:=(((ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioi).and hsect).and hpossect).exists
  have hx':0<x:=hx
  let h:=patchedProfile w0 x α
  have hhm:Measurable h:=patchedProfile_meas hw0 _ _
  have hhp:∀ t,0<h t:=patchedProfile_pos _ _ _
  have haeslice:(fun t=>w (1,t))=ᵐ[positiveLine]h := by
    filter_upwards [scale_ae_positive hx' hxs,scale_ae_positive hx' hxpos,ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioi] with t ht htp htpos
    have H:=hh x hx' (1,t) ⟨by norm_num,htpos⟩
    simp only [mul_one,mul_comm x t] at H
    change w (x,t*x)=w0 (x,t*x) at ht
    have he:w0 (x,t*x)/x^α=w (1,t):=by
      rw [←ht,H]; field_simp [(Real.rpow_pos_of_pos hx' α).ne']
    unfold h patchedProfile
    have hpos:0<w (1,t):=by rw [←he,←ht]; exact div_pos htp (Real.rpow_pos_of_pos hx' _)
    rw [he,if_pos hpos]
  let g:=homogeneousRep h α
  have hgm:Measurable g:=homogeneousRep_meas hhm _
  have hgp:∀ z∈Q,0<g z:=fun z _=>homogeneousRep_pos hhp α z
  have Hsec:∀ x>0,∀ᵐ y ∂positiveLine,w (x,y)=g (x,y):=by
    intro x hx
    filter_upwards [scale_ae_positive (one_div_pos.mpr hx) haeslice,
      ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioi] with y hy hyp
    have he:y*(1/x)=y/x:=by ring
    rw [he] at hy
    change w (x,y)=homogeneousRep h α (x,y)
    rw [homogeneous_at_slope hh hx hyp,homogeneousRep_formula h α (show (x,y)∈Q from ⟨hx,hyp⟩),hy]
  have hprod:g=ᵐ[volume.restrict Q]w0:=by
    change g=ᵐ[((volume:Measure ℝ).prod volume).restrict (Ioi 0 ×ˢ Ioi 0)] w0
    rw [←Measure.prod_restrict]
    apply (Measure.ae_prod_iff_ae_ae (p:=fun z=>g z=w0 z) (measurableSet_eq_fun hgm hw0)).mpr
    filter_upwards [hsect,ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioi] with xx hxx hxpos
    filter_upwards [Hsec xx hxpos,hxx] with y H H'
    exact H.symm.trans H'
  have hAE:w=ᵐ[volume.restrict Q]g:=hw.ae_eq_mk.trans hprod.symm
  have heQ:Q=ᵐ[(volume:Measure Point)]closedQ:=Measure.set_prod_ae_eq Ioi_ae_eq_Ici Ioi_ae_eq_Ici
  have hgl:LocallyIntegrableOn g closedQ:=hl.congr (by rw [←Measure.restrict_congr_set heQ]; exact hAE)
  refine ⟨g,weight_of_local hgm hgp hgl,homogeneousRep_homogeneous h α,hAE,?_⟩
  funext t
  unfold slicePrimitive primitive lineMass
  congr 1
  apply lintegral_congr_ae
  have H:∀ᵐ y ∂volume.restrict (Ioo (0:ℝ) t),w (1,y)=h y :=
    haeslice.filter_mono (ae_mono (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl))
  filter_upwards [H,ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioo] with y hy hyp
  change ENNReal.ofReal (w (1,y))=ENNReal.ofReal (homogeneousRep h α (1,y))
  rw [hy,homogeneousRep_formula h α (show (1,y)∈Q from ⟨by norm_num,hyp.1⟩)]
  simp

lemma mass_congr_Q {w g:Point→ℝ} (h:w=ᵐ[volume.restrict Q]g) {D:Set Point} (hD:D⊆Q) : mass w D=mass g D := by
  unfold mass
  apply lintegral_congr_ae
  exact (h.filter_mono (ae_mono (Measure.restrict_mono hD le_rfl))).mono (fun z hz=>congrArg ENNReal.ofReal hz)

lemma domainRatio_congr_Q {u u' v v':Point→ℝ} (hu:u=ᵐ[volume.restrict Q]u') (hv:v=ᵐ[volume.restrict Q]v')
    {D:Set Point} (hD:D⊆Q) (p q:ℝ) : domainRatio u v p q D=domainRatio u' v' p q D := by
  unfold domainRatio
  rw [mass_congr_Q hu hD,mass_congr_Q hv hD]
lemma C2_congr_Q {u u' v v':Point→ℝ} (hu:u=ᵐ[volume.restrict Q]u') (hv:v=ᵐ[volume.restrict Q]v') (p q:ℝ) :
    C2 u v p q=C2 u' v' p q := by
  unfold C2
  congr 1
  funext D
  rw [domainRatio_congr_Q hu hv D.property.2.1]
lemma A2_congr_Q {u u' v v':Point→ℝ} (hu:u=ᵐ[volume.restrict Q]u') (hv:v=ᵐ[volume.restrict Q]v') (p q:ℝ) :
    A2 u v p q=A2 u' v' p q := by
  unfold A2
  congr 1
  funext a
  congr 1
  funext b
  rw [domainRatio_congr_Q hu hv (rectangle_domain a.property b.property).2.1]

/-- No additional Borel hypothesis on the source weights is necessary:
local integrability supplies Lebesgue measurability, and the preceding
representative theorem preserves the actual angular primitives. -/
theorem source_rectangle_completed (prior:SinnamonPrior) {u v:Point→ℝ}
    (hup:∀ᵐ z ∂volume.restrict Q,0<u z) (hvp:∀ᵐ z ∂volume.restrict Q,0<v z)
    (hui:LocallyIntegrableOn u closedQ) (hvi:LocallyIntegrableOn v closedQ)
    {α β p q:ℝ} (ha:-2<α) (hb:-2<β) (hp:0<p) (hpq:p≤q)
    (scale:(α+2)/q=(β+2)/p) (huh:Homogeneous u α) (hvh:Homogeneous v β) :
    A2 u v p q≤C2 u v p q ∧ C2 u v p q≤(2:ℝ≥0∞)^(1/p)*A2 u v p q ∧
    heightCriterion u v (α+2) (β+2) p q=A2 u v p q := by
  obtain ⟨u',hu',hu'h,huAE,huS⟩:=homogeneous_borel_rep hui hup huh
  obtain ⟨v',hv',hv'h,hvAE,hvS⟩:=homogeneous_borel_rep hvi hvp hvh
  have hheight:heightCriterion u v (α+2) (β+2) p q=heightCriterion u' v' (α+2) (β+2) p q:=by
    unfold heightCriterion heightMass
    rw [huS,hvS]
  rw [A2_congr_Q huAE hvAE,C2_congr_Q huAE hvAE,hheight]
  exact source_rectangle_comparison prior hu'.1 hv'.1 hu'.2.1 hv'.2.1 hu'.locally_integrable hv'.locally_integrable ha hb hp hpq scale hu'h hv'h

end
end Barza
