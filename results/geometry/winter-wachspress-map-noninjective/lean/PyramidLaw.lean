import LinearLaw
import StripLaw

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal Pointwise
namespace WinterW

section Generic
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable [Measure.IsAddHaarMeasure (volume:Measure E)]

def heightRange (h:ℝ):Set ℝ:=Icc (min 0 h) (max 0 h)
def rheight (h s:ℝ):ℝ:=1-s/h
local instance (h s:ℝ):Decidable (s∈heightRange h):=Classical.propDecidable _

lemma rheight_equiv {h:ℝ}(hh:h≠0)(s:ℝ):
    rheight h s∈Icc 0 1↔s∈heightRange h:=by
  unfold rheight heightRange
  rcases lt_or_gt_of_ne hh with hm|hp
  · rw [min_eq_right hm.le,max_eq_left hm.le]
    constructor
    · intro hr
      have h1:s/h≤1:=by linarith [hr.1]
      have h2:0≤s/h:=by linarith [hr.2]
      exact ⟨by have H:1*h≤s:=(div_le_iff_of_neg hm).mp h1;linarith,
        by have H:s≤0*h:=(le_div_iff_of_neg hm).mp h2;linarith⟩
    · intro hs
      have h1:s/h≤1:=(div_le_iff_of_neg hm).mpr (by linarith [hs.1])
      have h2:0≤s/h:=(le_div_iff_of_neg hm).mpr (by linarith [hs.2])
      exact ⟨by linarith,by linarith⟩
  · rw [min_eq_left hp.le,max_eq_right hp.le]
    constructor
    · intro hr
      have h1:s/h≤1:=by linarith [hr.1]
      have h2:0≤s/h:=by linarith [hr.2]
      exact ⟨by have H:0*h≤s:=(le_div_iff₀ hp).mp h2;linarith,
        by have H:s≤1*h:=(div_le_iff₀ hp).mp h1;linarith⟩
    · intro hs
      have h1:s/h≤1:=(div_le_iff₀ hp).mpr (by linarith [hs.2])
      have h2:0≤s/h:=(le_div_iff₀ hp).mpr (by linarith [hs.1])
      exact ⟨by linarith,by linarith⟩

lemma rheight_eq {h:ℝ}(hh:h≠0)(s r:ℝ)(he:s=(1-r)*h):rheight h s=r:=by
  unfold rheight
  rw [he,mul_div_cancel_right₀ _ hh]
  ring

lemma rheight_recover {h:ℝ}(hh:h≠0)(s:ℝ):s=(1-rheight h s)*h:=by
  unfold rheight
  field_simp [hh]
  ring

/-- Entire fiber of a genuine pyramid, including its endpoint at
r=0. No bounded-base assumption is needed. -/
lemma pyramid_fibre (B:Set E){h:ℝ}(hh:h≠0)(s:ℝ):
    ((fun x:E=>(x,s)) ⁻¹' pyramidOver B h)=
      if s∈heightRange h then (rheight h s)•B else ∅:=by
  classical
  by_cases hs:s∈heightRange h
  · rw [if_pos hs]
    ext x
    constructor
    · rintro ⟨r,hr,y,hy,he⟩
      have he1:x=r•y:=(Prod.mk.inj he).1
      have he2:s=(1-r)*h:=(Prod.mk.inj he).2
      have hrr:=rheight_eq hh s r he2
      exact ⟨y,hy,by rw [hrr,he1]⟩
    · rintro ⟨y,hy,he⟩
      exact ⟨rheight h s,(rheight_equiv hh s).mpr hs,y,hy,Prod.ext he.symm (rheight_recover hh s)⟩
  · rw [if_neg hs]
    ext x
    constructor
    · rintro ⟨r,hr,y,hy,he⟩
      have he2:s=(1-r)*h:=(Prod.mk.inj he).2
      have hrr:=rheight_eq hh s r he2
      exact False.elim (hs ((rheight_equiv hh s).mp (hrr.symm▸hr)))
    · intro hfalse;exact False.elim hfalse

lemma pyramid_measurable (B:Set E)(hB:MeasurableSet B){h:ℝ}(hh:h≠0):
    MeasurableSet (pyramidOver B h):=by
  classical
  let R:E×ℝ→ℝ:=fun x=>rheight h x.2
  let A:Set (E×ℝ):={x | 0<R x∧R x≤1∧(R x)⁻¹•x.1∈B}
  let T:Set (E×ℝ):=if B.Nonempty then {(0,h)} else ∅
  have he:pyramidOver B h=A∪T:=by
    ext x
    constructor
    · rintro ⟨r,hr,u,hu,he⟩
      have h1:x.1=r•u:=congrArg Prod.fst he
      have h2:x.2=(1-r)*h:=congrArg Prod.snd he
      have hR:R x=r:=rheight_eq hh _ _ h2
      by_cases h0:r=0
      · right
        rw [show T={((0:E),h)} by simp [T,show B.Nonempty from ⟨u,hu⟩]]
        have hx1:x.1=0:=by simpa [h0] using h1
        have hx2:x.2=h:=by simpa [h0] using h2
        exact Prod.ext hx1 hx2
      · left
        refine ⟨by rw [hR];exact lt_of_le_of_ne hr.1 (Ne.symm h0),by rw [hR];exact hr.2,?_⟩
        rw [hR,h1,smul_smul,inv_mul_cancel₀ h0,one_smul]
        exact hu
    · rintro (ha|ht)
      · have hpos:0<R x:=ha.1
        have hne:R x≠0:=hpos.ne'
        refine ⟨R x,⟨hpos.le,ha.2.1⟩,(R x)⁻¹•x.1,ha.2.2,?_⟩
        apply Prod.ext
        · simp [smul_smul,hne]
        · exact rheight_recover hh x.2
      · by_cases hb:B.Nonempty
        · have hx:x=(0,h):=by simpa [T,hb] using ht
          obtain ⟨u,hu⟩:=hb
          exact ⟨0,⟨le_rfl,zero_le_one⟩,u,hu,by simp [hx]⟩
        · simp [T,hb] at ht
  rw [he]
  have hR:Continuous R:=continuous_const.sub (continuous_snd.div_const h)
  have hRm:Measurable R:=hR.measurable
  have hA:MeasurableSet A:=
    (measurableSet_lt measurable_const hRm).inter
      ((measurableSet_le hRm measurable_const).inter
        (hB.preimage (hRm.inv.smul measurable_fst)))
  have hT:MeasurableSet T:=by unfold T;split_ifs <;> simp
  exact hA.union hT

lemma height_integral (h:ℝ)(hh:h≠0)(d:ℕ):
    ∫ s in heightRange h,(rheight h s)^d=|h|/((d:ℝ)+1):=by
  have H:∫ s in (0:ℝ)..h,(rheight h s)^d=h/((d:ℝ)+1):=by
    unfold rheight
    rw [intervalIntegral.integral_comp_sub_div (f:=fun s:ℝ=>s^d) hh 1]
    simp [hh,integral_pow,smul_eq_mul,div_eq_mul_inv]
  unfold heightRange
  rw [integral_Icc_eq_integral_Ioc]
  rcases lt_or_gt_of_ne hh with hn|hp
  · rw [min_eq_right hn.le,max_eq_left hn.le,←intervalIntegral.integral_of_le hn.le,
      intervalIntegral.integral_symm,H,abs_of_neg hn]
    ring
  · rw [min_eq_left hp.le,max_eq_right hp.le,←intervalIntegral.integral_of_le hp.le,H,abs_of_pos hp]

/-- Full classical pyramid volume for arbitrary measurable base in
an actual real finite-dimensional Haar space. All premises discharged
by ordinary Mathlib Fubini and Haar scaling, including infinite volume,
height zero, and orientation. -/
theorem pyramidLaw_proved:PyramidProductLaw E (Module.finrank ℝ E):=by
  intro B h hB
  classical
  by_cases hh:h=0
  · subst h
    have H:pyramidOver B 0⊆(univ:Set E)×ˢ({0}:Set ℝ):=by
      rintro x ⟨r,hr,u,hu,rfl⟩
      simp
    have H0:(volume:Measure (E×ℝ)) (pyramidOver B 0)=0:=by
      apply le_antisymm _ bot_le
      calc
        _≤volume ((univ:Set E)×ˢ({0}:Set ℝ)):=measure_mono H
        _=0:=by
          change ((volume:Measure E).prod volume) _=0
          rw [Measure.prod_prod]
          simp
    unfold volE
    rw [H0]
    simp
  · let d:=Module.finrank ℝ E
    let f:ℝ→ℝ:=fun s=>(rheight h s)^d
    have hcont:Continuous f:=(continuous_const.sub (continuous_id.div_const h)).pow _
    have hfmeas:Measurable f:=hcont.measurable
    have hfint:IntegrableOn f (heightRange h):=hcont.continuousOn.integrableOn_Icc
    have hfnon:0≤ᵐ[(volume:Measure ℝ).restrict (heightRange h)] f:=
      (ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ (fun s hs=>pow_nonneg ((rheight_equiv hh s).mpr hs).1 _))
    have fibres:∀ s:ℝ,(volume:Measure E) ((fun x:E=>(x,s)) ⁻¹' pyramidOver B h)=
      (heightRange h).indicator (fun s=>ENNReal.ofReal (f s)*(volume:Measure E) B) s:=by
      intro s
      rw [pyramid_fibre B hh]
      by_cases hs:s∈heightRange h
      · rw [if_pos hs,indicator_of_mem hs,Measure.addHaar_smul_of_nonneg _ ((rheight_equiv hh s).mpr hs).1]
      · rw [if_neg hs,indicator_of_notMem hs,measure_empty]
    unfold volE
    change (((volume:Measure E).prod volume) (pyramidOver B h)).toReal=_
    rw [Measure.prod_apply_symm (pyramid_measurable B hB hh)]
    simp_rw [fibres]
    rw [lintegral_indicator (show MeasurableSet (heightRange h) from measurableSet_Icc),lintegral_mul_const _ hfmeas.ennreal_ofReal,
      ←ofReal_integral_eq_lintegral_ofReal hfint hfnon,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (integral_nonneg_of_ae hfnon)]
    change (∫ s in heightRange h,(rheight h s)^d)*(volume B).toReal=_
    rw [height_integral h hh d]

end Generic

instance spaceHaar (k:ℕ):Measure.IsAddHaarMeasure (volume:Measure (Space k)):=by
  induction k with
  | zero=>exact haarV3
  | succ k ih=>
    letI := ih
    change Measure.IsAddHaarMeasure ((volume:Measure (Space k)).prod volume)
    exact Measure.prod.instIsAddHaarMeasure _ _

theorem allPyramid_proved:AllPyramidLaws:=by
  intro k
  rw [←dimension k]
  exact pyramidLaw_proved

#print axioms pyramidLaw_proved
#print axioms allPyramid_proved
end WinterW
