import PyramidLaw

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
namespace WinterW

/-- The two equivalent conventions for a pyramid (base at height h
and apex zero, or base at zero and apex −h) differ only by a
translation and reassociation of the standard product coordinates. -/
lemma pyramid3_reassoc (B:Set V2)(h:ℝ):
    (fun x:V2×ℝ=>x+(0,h)) ⁻¹'
        ((MeasurableEquiv.prodAssoc : (V2×ℝ)≃ᵐ V3) ⁻¹' pyramid3 B h)=
      pyramidOver B (-h):=by
  ext x
  rcases x with ⟨⟨a,b⟩,s⟩
  have hshift:(MeasurableEquiv.prodAssoc : (V2×ℝ)≃ᵐ V3) (((a,b),s)+(0,h))=(a,b,s+h):=by
    rw [show (((a,b),s):V2×ℝ)+(0,h)=((a,b),s+h) by simp]
    rfl
  constructor
  · intro hx
    change (MeasurableEquiv.prodAssoc : (V2×ℝ)≃ᵐ V3) (((a,b),s)+(0,h))∈pyramid3 B h at hx
    rw [hshift] at hx
    obtain ⟨r,hr,v,⟨u,hu,rfl⟩,he⟩:=hx
    have H1:a=r*u.1:=congrArg Prod.fst he
    have H2:b=r*u.2:=congrArg (fun v:V3=>v.2.1) he
    have H3:s+h=r*h:=congrArg (fun v:V3=>v.2.2) he
    refine ⟨r,hr,u,hu,?_⟩
    apply Prod.ext
    · exact Prod.ext H1 H2
    · change s=(1-r)*(-h)
      linarith
  · rintro ⟨r,hr,u,hu,he⟩
    have H1:a=r*u.1:=congrArg (fun v:V2×ℝ=>v.1.1) he
    have H2:b=r*u.2:=congrArg (fun v:V2×ℝ=>v.1.2) he
    have H3:s=(1-r)*(-h):=congrArg Prod.snd he
    change (MeasurableEquiv.prodAssoc : (V2×ℝ)≃ᵐ V3) (((a,b),s)+(0,h))∈pyramid3 B h
    rw [hshift]
    refine ⟨r,hr,(u.1,u.2,h),⟨u,hu,rfl⟩,?_⟩
    apply Prod.ext
    · exact H1
    · exact Prod.ext H2 (by change s+h=r*h;linarith)

theorem pyramid3Law_proved:Pyramid3Law:=by
  intro B h hB
  let e: (V2×ℝ)≃ᵐ V3:=MeasurableEquiv.prodAssoc
  have hp:MeasurePreserving e volume volume:=volume_preserving_prodAssoc
  letI : Measure.IsAddHaarMeasure (volume:Measure (V2×ℝ)):=Measure.prod.instIsAddHaarMeasure _ _
  have Hvol:(volume:Measure V3) (pyramid3 B h)=
      (volume:Measure (V2×ℝ)) (pyramidOver B (-h)):=by
    calc
      _=(volume:Measure (V2×ℝ)) (e ⁻¹' pyramid3 B h):=by
        rw [←hp.map_eq,MeasurableEquiv.map_apply]
      _=(volume:Measure (V2×ℝ)) ((fun x:V2×ℝ=>x+(0,h)) ⁻¹' (e ⁻¹' pyramid3 B h)):=by
        rw [measure_preimage_add_right]
      _=_:=by rw [pyramid3_reassoc]
  unfold vol3
  rw [Hvol]
  change volE (pyramidOver B (-h))=|h|/3*vol2 B
  have H:=pyramidLaw_proved (E:=V2) B (-h) hB
  have hd:Module.finrank ℝ V2=2:=by norm_num [Module.finrank_prod]
  rw [hd,abs_neg] at H
  norm_num at H
  exact H

#print axioms pyramid3Law_proved
end WinterW
