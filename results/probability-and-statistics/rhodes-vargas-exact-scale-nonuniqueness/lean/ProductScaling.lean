import ScaleLaw
open MeasureTheory Set
open scoped ENNReal NNReal
set_option maxHeartbeats 1500000
set_option linter.style.haveILetI false
namespace RV
noncomputable section
/-- Joint scaling of the product. Both log factors are independent and are
summed *before* taking the common scalar. No product scaling premise. -/
theorem mixed_scaling (N:NormalFacts) (H:HaarLaw) {v w:ℝ} (hv:0≤v) (hw:0≤w)
    (P:OneLaw v) (Q:OneLaw w) (l:ℝ) (hl:0<l) (hl1:l<1) :
    (mixed H P Q).map (zoom2 l hl.ne') =
      ((nu (v+w) (logt l)).prod (mixed H P Q)).map (twoScaled l) := by
  let t:=logt l
  let A:=nu v t
  let B:=nu w t
  letI : IsProbabilityMeasure A := nu_prob N hv (logt_nonneg hl hl1)
  letI : IsProbabilityMeasure B := nu_prob N hw (logt_nonneg hl hl1)
  let Z := ((A.prod P.law).prod (B.prod Q.law))
  let Z' := (A.prod B).prod (P.law.prod Q.law)
  let f : (ℝ×R1)×(ℝ×R1)→R1×R1 := Prod.map (oneScaled l) (oneScaled l)
  have hf:Measurable f := (oneScaled_meas l).prodMap (oneScaled_meas l)
  let sh : (ℝ×R1)×(ℝ×R1)→(ℝ×ℝ)×(R1×R1) := fun p=>((p.1.1,p.2.1),(p.1.2,p.2.2))
  have hs:Measurable sh := by unfold sh; fun_prop
  let G : O×((ℝ×ℝ)×(R1×R1)) → R2 :=
    (fun p:ℝ≥0×R2=>RM.smul p.1 p.2) ∘ (fun x=>(fac2 l (x.2.1.1+x.2.1.2),locFun (x.1,x.2.2)))
  have hG:Measurable G := by
    have H1 : Measurable (fun x:O×((ℝ×ℝ)×(R1×R1))=>fac2 l (x.2.1.1+x.2.1.2)) := (fac2_meas l).comp (by fun_prop)
    have hpair : Measurable (fun x:O×((ℝ×ℝ)×(R1×R1))=>(x.1,x.2.2)) := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    have H2 : Measurable (locFun ∘ (fun x:O×((ℝ×ℝ)×(R1×R1))=>(x.1,x.2.2))) := locFun_meas.comp hpair
    exact RM.scale_meas.comp (H1.prodMk H2)
  have E1: (mixed H P Q).map (zoom2 l hl.ne') =
      (H.law.prod Z).map (fun x=>locFun (x.1,f x.2)) := by
    rw [zoom_mixed1 H P Q l hl, P.scaling l hl hl1,Q.scaling l hl hl1]
    have hmap: Z.map f=((A.prod P.law).map (oneScaled l)).prod ((B.prod Q.law).map (oneScaled l)) :=
      Law.pair _ _ (oneScaled_meas l) (oneScaled_meas l)
    change (H.law.prod _).map locFun = _
    rw [←hmap,← Measure.map_id (μ:=H.law),←Law.pair _ _ measurable_id hf,
      Measure.map_map locFun_meas (measurable_id.prodMap hf)]
    simp only [Measure.map_id]
    rfl
  have E2: (H.law.prod Z).map (fun x=>locFun (x.1,f x.2)) = (H.law.prod Z').map G := by
    have HZ: Z.map sh=Z' := Law.shuffle A P.law B Q.law
    rw [←HZ,←Measure.map_id (μ:=H.law),←Law.pair _ _ measurable_id hs,
      Measure.map_map hG (measurable_id.prodMap hs)]
    simp only [Measure.map_id]
    congr 1
    funext x
    change makeLocal (RM.smul (fac l x.2.1.1) (cut1 x.2.1.2),
      RM.smul (fac l x.2.2.1) (cut1 x.2.2.2)) x.1 =
      RM.smul (fac2 l (x.2.1.1+x.2.2.1)) (cut2 (make (x.2.1.2,x.2.2.2) x.1))
    rw [makeLocal_smul,fac_mul hl,makeLocal_cut (x.2.1.2,x.2.2.2) x.1]
    rfl
  have E3: (H.law.prod Z').map G =
      ((A.prod B).prod (H.law.prod (P.law.prod Q.law))).map
        (fun x=>twoScaled l (x.1.1+x.1.2,mixFun x.2)) := by
    rw [←move_first H.law (A.prod B) (P.law.prod Q.law),
      Measure.map_map (show Measurable (fun x:(ℝ×ℝ)×(O×(R1×R1)) =>
        twoScaled l (x.1.1+x.1.2,mixFun x.2)) from
        (twoScaled_meas l).comp ((by fun_prop : Measurable (fun x:(ℝ×ℝ)×(O×(R1×R1))=>x.1.1+x.1.2)).prodMk
          (mixFun_meas.comp measurable_snd))) (by fun_prop)]
    rfl
  have E4: ((A.prod B).prod (H.law.prod (P.law.prod Q.law))).map
        (fun x=>twoScaled l (x.1.1+x.1.2,mixFun x.2)) =
      ((nu (v+w) t).prod (mixed H P Q)).map (twoScaled l) := by
    have hN: (A.prod B).map (fun x:ℝ×ℝ=>x.1+x.2)=nu (v+w) t :=
      nu_add_parameter N hv hw (logt_nonneg hl hl1)
    rw [←hN,mixed,←Law.pair _ _ (by fun_prop) mixFun_meas,
      Measure.map_map (twoScaled_meas l) (show Measurable
        (Prod.map (fun x:ℝ×ℝ=>x.1+x.2) mixFun) from (by fun_prop : Measurable (fun x:ℝ×ℝ=>x.1+x.2)).prodMap mixFun_meas)]
    rfl
  exact E1.trans (E2.trans (E3.trans E4))

end
end RV
