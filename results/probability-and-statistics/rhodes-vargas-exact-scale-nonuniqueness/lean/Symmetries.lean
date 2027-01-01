import ScaleLaw
open MeasureTheory Set
open scoped ENNReal NNReal
set_option maxHeartbeats 800000
namespace RV
noncomputable section

lemma rot_fixed_meas (q:O):Measurable (rotRM q) :=
  RM.push_meas (linearO q).toHomeomorph
lemma make_fixed_meas (q:O):Measurable (fun p:R1×R1=>make p q) :=
  make_meas.comp (measurable_id.prodMk measurable_const)
lemma loc_fixed_meas (q:O):Measurable (fun p:R1×R1=>makeLocal p q) :=
  cut2_meas.comp (make_fixed_meas q)

lemma mixed_iso (H:HaarLaw) {v w:ℝ} (P:OneLaw v) (Q:OneLaw w) (q:O) :
    (mixed H P Q).map (rotRM q)=mixed H P Q := by
  let f : O×(R1×R1)→O×(R1×R1) := Prod.map (compO q) id
  have hf:Measurable f := (left_meas q).prodMap measurable_id
  have Hf: (H.law.prod (P.law.prod Q.law)).map f = H.law.prod (P.law.prod Q.law) := by
    rw [show (H.law.prod (P.law.prod Q.law)).map f =
      (H.law.map (compO q)).prod ((P.law.prod Q.law).map id) from
        Law.pair _ _ (left_meas q) measurable_id,H.left,Measure.map_id]
  unfold mixed
  rw [Measure.map_map (rot_fixed_meas q) mixFun_meas, ← Hf,Measure.map_map mixFun_meas hf]
  rw [Hf] -- normalize accidental rewrite under original map if present
  congr 1
  funext x
  exact rot_comp q x.1 (RM.prod x.2.1 x.2.2)

lemma shift_make (a:Plane) (q:O) (p:R1×R1) :
    RM.push (shift2 a) (make p q)=
      make (RM.push (shift1 (act (trans q) a).1) p.1,
        RM.push (shift1 (act (trans q) a).2) p.2) q := by
  unfold make
  rw [shift_rot]
  rw [show shift2 (act (trans q) a)=
       (shift1 (act (trans q) a).1).prodCongr (shift1 (act (trans q) a).2) from rfl,
    push_prod]

lemma fixed_station {v w:ℝ} (P:OneLaw v) (Q:OneLaw w) (a:Plane) (q:O) :
    (P.law.prod Q.law).map (fun p=>RM.push (shift2 a) (make p q)) =
      (P.law.prod Q.law).map (fun p=>make p q) := by
  let f : R1×R1→R1×R1 := Prod.map (RM.push (shift1 (act (trans q) a).1))
    (RM.push (shift1 (act (trans q) a).2))
  have hf:Measurable f := (RM.push_meas _).prodMap (RM.push_meas _)
  have he: (P.law.prod Q.law).map f=P.law.prod Q.law := by
    rw [show (P.law.prod Q.law).map f=
      (P.law.map (RM.push (shift1 (act (trans q) a).1))).prod
        (Q.law.map (RM.push (shift1 (act (trans q) a).2))) from
          Law.pair _ _ (RM.push_meas _) (RM.push_meas _), P.station,Q.station]
  calc
    _ = ((P.law.prod Q.law).map f).map (fun p=>make p q) := by
      rw [Measure.map_map (make_fixed_meas q) hf]
      congr 1
      funext p
      exact shift_make a q p
    _ = _ := by rw [he]

/-- Stationarity for the rotation mixture, conditioning on its single
orientation. The coordinate translations depend on that orientation. -/
theorem mixed_station (H:HaarLaw) {v w:ℝ} (P:OneLaw v) (Q:OneLaw w) (a:Plane) :
    (mixed H P Q).map (RM.push (shift2 a))=mixed H P Q := by
  let f : O×(R1×R1)→R2 := fun x=>RM.push (shift2 a) (mixFun x)
  have hf:Measurable f:=(RM.push_meas _).comp mixFun_meas
  unfold mixed
  rw [Measure.map_map (RM.push_meas _) mixFun_meas]
  change (H.law.prod (P.law.prod Q.law)).map f =
    (H.law.prod (P.law.prod Q.law)).map mixFun
  ext s hs
  rw [Measure.map_apply hf hs,Measure.map_apply mixFun_meas hs,
    Measure.prod_apply (hf hs),Measure.prod_apply (mixFun_meas hs)]
  apply lintegral_congr
  intro q
  have h:=congrArg (fun m:Measure R2=>m s) (fixed_station P Q a q)
  have hm:Measurable (fun p:R1×R1=>RM.push (shift2 a) (make p q)) :=
    (RM.push_meas _).comp (make_fixed_meas q)
  rw [Measure.map_apply hm hs,Measure.map_apply (make_fixed_meas q) hs] at h
  exact h

lemma ae_pair {A C:Type*} [MeasurableSpace A] [MeasurableSpace C]
    {P:Measure A} {Q:Measure C} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {U:A→Prop} {V:C→Prop} (hU:∀ᵐ a ∂P,U a) (hV:∀ᵐ b ∂Q,V b) :
    ∀ᵐ z ∂P.prod Q,U z.1 ∧ V z.2 := by
  have hp:(P.prod Q).map Prod.fst=P := by simp
  have hq:(P.prod Q).map Prod.snd=Q := by simp
  rw [←hp] at hU
  rw [←hq] at hV
  exact (ae_of_ae_map measurable_fst.aemeasurable hU).and (ae_of_ae_map measurable_snd.aemeasurable hV)

lemma mixed_nonzero (H:HaarLaw) {v w:ℝ} (P:OneLaw v) (Q:OneLaw w) :
    ∀ᵐ (m:R2) ∂mixed H P Q, 0<(m:Measure Plane) B := by
  have hs:MeasurableSet {m:R2 | 0<(m:Measure Plane) B} :=
    measurableSet_lt measurable_const ((Measure.measurable_coe B_meas).comp RM.coe_meas)
  rw [mixed,ae_map_iff mixFun_meas.aemeasurable hs]
  have hpair := ae_pair P.full Q.full
  have hwhole : ∀ᵐ x ∂H.law.prod (P.law.prod Q.law),
      True ∧ Full (x.2.1:Measure ℝ) ∧ Full (x.2.2:Measure ℝ) :=
    ae_pair (show ∀ᵐ _ ∂H.law, True from Filter.Eventually.of_forall fun _=>trivial) hpair
  filter_upwards [hwhole] with x hx
  change 0<((RM.prod x.2.1 x.2.2:R2):Measure Plane).map (act x.1) B
  rw [Measure.map_apply (act_meas x.1) B_meas,act_preimage_B]
  exact prod_pos _ _ hx.2.1 hx.2.2

lemma mixed_mean (H:HaarLaw) {v w:ℝ} (P:OneLaw v) (Q:OneLaw w) :
    bary (mixed H P Q) (fun m:R2=>(m:Measure Plane)) = (volume:Measure Plane) := by
  have hm : Measurable (fun p:R1×R1=>((RM.prod p.1 p.2:R2):Measure Plane)) :=
    RM.coe_meas.comp RM.prod_meas
  have hprod: bary (P.law.prod Q.law) (fun p:R1×R1=>((p.1:Measure ℝ).prod (p.2:Measure ℝ))) =
      (volume:Measure Plane) := by
    change _ = (volume:Measure ℝ).prod volume
    exact bary_prod P.law Q.law RM.coe_meas RM.coe_meas hm P.mean Q.mean
  unfold mixed bary
  rw [Measure.map_map RM.coe_meas mixFun_meas]
  change bary (H.law.prod (P.law.prod Q.law))
    (fun p:O×(R1×R1)=>((p.2.1:Measure ℝ).prod (p.2.2:Measure ℝ)).map (act p.1))=volume
  let _ : Measure.IsAddHaarMeasure (volume:Measure Plane) := MeasureTheory.Measure.prod.instIsAddHaarMeasure (volume:Measure ℝ) (volume:Measure ℝ)
  exact bary_rot H.law (P.law.prod Q.law) hm (RM.coe_meas.comp mixFun_meas) hprod

end
end RV
