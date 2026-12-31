import MeasureDecode
namespace Burton
open MeasureTheory Set
open scoped ENNReal

abbrev Raw := (Cube Site×Cube Site)×Cube Port
abbrev InputIndex := Site×Fin 9

noncomputable def pack (r:Raw) : Input :=
  labelsToObserved (fun z=>decide (r.1.1 z=1)) r.1.2 r.2

-- colorBit ∘ bit-to-color is the exact identity.
theorem colorBit_read (b:Bit) : colorBit (decide (b=1))=b := by rcases bit_zero_or_one b with h|h <;> simp [h,colorBit]
theorem pack_marker (r:Raw) (z:Site) : pack r z 0=r.1.1 z := by simp [pack,colorBit_read]
theorem pack_seed (r:Raw) (z:Site) : pack r z 1=r.1.2 z := by simp [pack]
theorem pack_prim (r:Raw) (p:Port) : inputPrim (pack r) p=r.2 p := by simp [inputPrim,readMasks,pack]
theorem pack_color (r:Raw) : inputColor (pack r)=fun z=>decide (r.1.1 z=1) := by
  funext z; simp [inputColor,readMarkers,pack_marker]
theorem pack_seedFun (r:Raw) : inputSeed (pack r)=r.1.2 := by funext z; exact pack_seed r z
theorem pack_primFun (r:Raw) : inputPrim (pack r)=r.2 := by funext p; exact pack_prim r p

theorem pack_meas : Measurable pack := by
  apply measurable_pi_lambda
  intro z
  apply measurable_pi_lambda
  intro b
  refine Fin.addCases (m:=2) (n:=7) ?_ ?_ b
  · intro j
    fin_cases j
    · simpa [pack,colorBit_read,Function.comp_def] using
        (measurable_pi_apply z).comp (measurable_fst.comp measurable_fst : Measurable (fun x:Raw=>x.1.1))
    · simpa [pack,Function.comp_def] using
        (measurable_pi_apply z).comp (measurable_snd.comp measurable_fst : Measurable (fun x:Raw=>x.1.2))
  · intro p
    simpa [pack,Function.comp_def] using (measurable_pi_apply (z,p)).comp (measurable_snd : Measurable (fun x:Raw=>x.2))

def flat (X:Input) : Cube InputIndex := fun p=>X p.1 p.2
def unflat (x:Cube InputIndex) : Input := fun z b=>x (z,b)
theorem flat_meas : Measurable flat:=measurable_pi_lambda _ fun p=>(measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
theorem unflat_meas : Measurable unflat:=measurable_pi_lambda _ fun z=>measurable_pi_lambda _ fun b=>measurable_pi_apply (z,b)

def indexEquiv : (Site⊕Site)⊕Port ≃ InputIndex where
  toFun := Sum.elim (Sum.elim (fun z=>(z,0)) (fun z=>(z,1))) (fun p=>(p.1,Fin.natAdd 2 p.2))
  invFun := fun p=>Fin.addCases (m:=2) (n:=7) (motive:=fun _=>(Site⊕Site)⊕Port)
    (fun b=>Sum.inl (if b.val=0 then Sum.inl p.1 else Sum.inr p.1))
    (fun b=>Sum.inr (p.1,b)) p.2
  left_inv := by
    rintro ((z|z)|p)
    · rfl
    · rfl
    · simp
  right_inv := by
    rintro ⟨z,b⟩
    refine Fin.addCases (m:=2) (n:=7) ?_ ?_ b
    · intro j; fin_cases j <;> rfl
    · intro p; simp

def join {I J:Type} (p:Cube I×Cube J) : Cube (I⊕J) := Sum.elim p.1 p.2
theorem join_meas {I J:Type} : Measurable (@join I J) := by
  apply measurable_pi_lambda
  intro j
  cases j with
  | inl i =>
    change Measurable (fun x:Cube I×Cube J=>x.1 i)
    exact (measurable_pi_apply i).comp measurable_fst
  | inr j =>
    change Measurable (fun x:Cube I×Cube J=>x.2 j)
    exact (measurable_pi_apply j).comp measurable_snd

noncomputable def rawFlat (r:Raw) : Cube InputIndex := flat (pack r)
theorem rawFlat_meas : Measurable rawFlat:=flat_meas.comp pack_meas

theorem rawFlat_eq (r:Raw) : rawFlat r=(join (join r.1,r.2))∘indexEquiv.symm := by
  funext p
  obtain ⟨q,rfl⟩:=indexEquiv.surjective p
  simp only [Function.comp_apply,Equiv.symm_apply_apply]
  rcases q with (z|z)|p
  · exact pack_marker r z
  · exact pack_seed r z
  · simp [rawFlat,flat,pack,join,indexEquiv]

/-- Ordinary independent probability measures for marker, seed, masks. -/
noncomputable def rawLaw (μe μs:Measure (Cube Site)) (μu:Measure (Cube Port)) : Measure Raw :=
  (μe.prod μs).prod μu

theorem rawFlat_fair (facts:FairProductFacts) (μe μs:Measure (Cube Site)) (μu:Measure (Cube Port))
    (he:Fair μe) (hs:Fair μs) (hu:Fair μu) :
    Fair (Measure.map rawFlat (rawLaw μe μs μu)) := by
  letI : IsProbabilityMeasure μe:=⟨he.1⟩
  letI : IsProbabilityMeasure μs:=⟨hs.1⟩
  letI : IsProbabilityMeasure μu:=⟨hu.1⟩
  let μl:=Measure.map (@join Site Site) (μe.prod μs)
  have hl:Fair μl:=facts.joinLaw μe μs he hs
  have hh:Fair (Measure.map (@join (Site⊕Site) Port) (μl.prod μu)):=facts.joinLaw μl μu hl hu
  have hRename:=facts.renameLaw indexEquiv _ hh
  have hme:Measurable (fun x:Cube ((Site⊕Site)⊕Port)=>x∘indexEquiv.symm):=
    measurable_pi_lambda _ fun _=>measurable_pi_apply _
  have hJ:Measurable (fun r:Raw=>(join r.1,r.2)):= (join_meas.comp measurable_fst).prodMk measurable_snd
  have hmap:Measure.map (fun r:Raw=>(join r.1,r.2)) (rawLaw μe μs μu)=μl.prod μu:=by
    exact (Measure.map_prod_map (μe.prod μs) μu join_meas measurable_id).symm.trans (by simp [μl])
  rw [←hmap,Measure.map_map join_meas hJ,Measure.map_map hme (join_meas.comp hJ)] at hRename
  have hh' : rawFlat = (fun x:Cube ((Site⊕Site)⊕Port)=>x∘indexEquiv.symm) ∘ join ∘ (fun r:Raw=>(join r.1,r.2)):=funext rawFlat_eq
  rw [hh']
  exact hRename

noncomputable def rawObserved (r:Raw) : Observed :=
  observed (inputColor (pack r)) (inputSeed (pack r)) (inputPrim (pack r))
theorem rawObserved_meas : Measurable rawObserved:=observed_input_meas.comp pack_meas

noncomputable def rawSide (a:Bool) (m:ℤ) (r:Raw) : Observed :=
  sideObserved (inputColor (pack r)) (inputSeed (pack r)) (inputPrim (pack r)) a m

theorem rawSide_meas (a:Bool) (m:ℤ) : Measurable (rawSide a m) := by
  apply measurable_pi_lambda
  intro z
  apply measurable_pi_lambda
  intro b
  refine Fin.addCases (m:=2) (n:=7) ?_ ?_ b
  · intro j
    fin_cases j
    · simpa [rawSide,sideObserved,pack_color,colorBit_read,Function.comp_def] using
        (measurable_pi_apply z).comp (measurable_fst.comp measurable_fst : Measurable (fun x:Raw=>x.1.1))
    · simpa [rawSide,sideObserved,pack_seedFun,Function.comp_def] using
        (measurable_pi_apply z).comp (measurable_snd.comp measurable_fst : Measurable (fun x:Raw=>x.1.2))
  · intro p
    simpa [rawSide,sideObserved,Function.comp_def] using (hidden_input_meas a m (z,p)).comp pack_meas

noncomputable def retargetInput (a:Bool) (m:ℤ) (x:Input) : Port→Bit :=
  retarget (actualSystem (inputColor x) (inputSeed x))
    (actualPivot _ _) (hiddenPivot _ _ a m) (inputPrim x)

def RetargetCase (a:Bool) (m:ℤ) (p:Port) (C:Finset Site) (x:Input) : Prop :=
  Cluster (inputColor x) C ∧ (hiddenRule a m).pivot C=p

theorem retargetCase_meas (a:Bool) (m:ℤ) (p:Port) (C:Finset Site) :
    MeasurableSet {x|RetargetCase a m p C x} := by
  classical
  by_cases h:(hiddenRule a m).pivot C=p
  · simpa [RetargetCase,h] using measurable_cluster C
  · simp [RetargetCase,h]

theorem retargetInput_meas (a:Bool) (m:ℤ) : Measurable (retargetInput a m) := by
  classical
  apply measurable_pi_lambda
  intro p
  let A:Set Input:={x|∃C:Finset Site,RetargetCase a m p C x ∧ inputPrim x ((anchor C),0)=1}
  let B:Set Input:={x|∃C:Finset Site,RetargetCase a m p C x}
  have hA:MeasurableSet A:=CylinderHelp.union_meas _ fun C=>
    (retargetCase_meas a m p C).inter (measurable_input_prim (anchor C,0) (measurableSet_singleton 1))
  have hB:MeasurableSet B:=CylinderHelp.union_meas _ (retargetCase_meas a m p)
  have he:(fun x=>retargetInput a m x p)=A.piecewise (fun _=>1)
    (B.piecewise (fun _=>0) (fun x=>masks (inputColor x) (inputSeed x) (inputPrim x) p)) := by
    funext x
    by_cases hB':x∈B
    · have hB'' := hB'
      obtain ⟨C,hC,hp⟩:=hB''
      let D:OpenCluster (inputColor x):=⟨C,hC⟩
      have hp':p=(hiddenPivot (inputColor x) (inputSeed x) a m D).val:=by
        rw [←rulePivot_hidden]
        exact hp.symm
      have hret:retargetInput a m x p=inputPrim x (anchor C,0):=by
        unfold retargetInput
        rw [hp',retarget_pivot]
        rfl
      rcases bit_zero_or_one (inputPrim x (anchor C,0)) with h0|h1
      · have hnot:x∉A:=by
          rintro ⟨E,⟨hE,hpE⟩,hbit⟩
          let D':OpenCluster (inputColor x):=⟨E,hE⟩
          have hpE':p∈portBlock E:=by rw [←hpE]; exact (hiddenRule a m).valid E hE.1
          have hpC':p∈portBlock C:=by rw [←hp]; exact (hiddenRule a m).valid C hC.1
          have he:C=E:=congrArg Subtype.val (block_unique D D' hpC' hpE')
          rw [←he,h0] at hbit
          exact zero_ne_one hbit
        simp [hret,h0,hnot,hB',Set.piecewise]
      · have hyes:x∈A:=⟨C,⟨hC,hp⟩,h1⟩
        simp [hret,h1,hyes,Set.piecewise]
    · have hnot:x∉A:=fun h=>hB' (by obtain ⟨C,hC,_⟩:=h; exact ⟨C,hC⟩)
      simp [hnot,hB',Set.piecewise]
      unfold retargetInput masks
      cases h:owner (inputColor x) p with
      | none=>
        rw [retarget_free _ _ _ _ h,mask_free _ _ _ h]
      | some C=>
        have hn:p≠(hiddenPivot (inputColor x) (inputSeed x) a m C).val:=by
          intro he'
          apply hB'
          refine ⟨C.val,C.property,?_⟩
          rw [←rulePivot_hidden] at he'
          exact he'.symm
        exact retarget_nonpivot _ _ _ _ h hn
  rw [he]
  exact measurable_const.piecewise hA (measurable_const.piecewise hB (mask_input_meas p))

noncomputable def rawRetarget (a:Bool) (m:ℤ) (r:Raw) : Raw :=
  (r.1,retargetInput a m (pack r))

theorem rawRetarget_preserving (facts:FairProductFacts) (skew:SkewProductFact)
    (μe μs:Measure (Cube Site)) (μu:Measure (Cube Port))
    (he:Fair μe) (hs:Fair μs) (hu:Fair μu) (a:Bool) (m:ℤ) :
    Measure.map (rawRetarget a m) (rawLaw μe μs μu)=rawLaw μe μs μu := by
  letI : IsProbabilityMeasure μe:=⟨he.1⟩
  letI : IsProbabilityMeasure μs:=⟨hs.1⟩
  letI : IsProbabilityMeasure μu:=⟨hu.1⟩
  apply skew _ _ (μe.prod μs) μu (by simp) hu.1 _ ((retargetInput_meas a m).comp pack_meas)
  intro l
  have heq : (fun u:Cube Port=>retargetInput a m (pack (l,u))) =
      retarget (actualSystem (fun z=>decide (l.1 z=1)) l.2)
        (actualPivot _ _) (hiddenPivot _ _ a m) := by
    funext u p
    unfold retargetInput
    rw [pack_color,pack_seedFun,pack_primFun]
  change Measure.map (fun u=>retargetInput a m (pack (l,u))) μu=μu
  rw [heq]
  exact retarget_preserving facts _ _ _ _ hu

theorem rawSide_retarget (a:Bool) (m:ℤ) (r:Raw) :
    rawSide a m (rawRetarget a m r)=rawObserved r := by
  unfold rawSide rawRetarget rawObserved
  simp only [pack_color,pack_seedFun,pack_primFun]
  unfold retargetInput
  rw [pack_color,pack_seedFun,pack_primFun]
  exact observed_retarget_side (fun z=>decide (r.1.1 z=1)) r.1.2 r.2 a m

def restrictField (S:Set Site) (X:Observed) : S→State := fun z=>X z.val
theorem restrictField_meas (S:Set Site) : Measurable (restrictField S):=
  measurable_pi_lambda _ fun _=>measurable_pi_apply _

def idxSide (r a:Bool) (m:ℤ) : Set InputIndex := {p|p.1∈side r a m}
noncomputable def extendSide (S:Set InputIndex) (x:S→Bit) : Cube InputIndex := by
  classical
  exact fun p=>if h:p∈S then x ⟨p,h⟩ else 0
theorem extendSide_meas (S:Set InputIndex) : Measurable (extendSide S) := by
  classical
  apply measurable_pi_lambda
  intro p
  by_cases h:p∈S
  · simpa [extendSide,h] using (measurable_pi_apply (⟨p,h⟩:S) : Measurable (fun x:S→Bit=>x ⟨p,h⟩))
  · simpa [extendSide,h] using (measurable_const:Measurable (fun _ : S→Bit=> (0:Bit)))

noncomputable def localSideMap (r a:Bool) (m:ℤ) (x:Cube InputIndex) : side r a m→State :=
  restrictField (side r a m) (sideObserved (inputColor (unflat x)) (inputSeed (unflat x))
    (inputPrim (unflat x)) a m)

theorem localSideMap_local {x y:Cube InputIndex} {r a:Bool} {m:ℤ}
    (h:∀p∈idxSide r a m,x p=y p) : localSideMap r a m x=localSideMap r a m y := by
  funext z b
  apply sideObserved_local (r:=r)
  · intro w hw
    simp [inputColor,readMarkers,unflat,h (w,0) hw] <;> rfl
  · intro w hw
    exact h (w,1) hw
  · intro p hp
    exact h (p.1,Fin.natAdd 2 p.2) hp
  · exact z.property

theorem localSideMap_meas (r a:Bool) (m:ℤ) : Measurable (localSideMap r a m) := by
  apply measurable_pi_lambda
  intro z
  apply measurable_pi_lambda
  intro b
  refine Fin.addCases (m:=2) (n:=7) ?_ ?_ b
  · intro j
    fin_cases j
    · change Measurable (fun x:Cube InputIndex=>labelsToObserved (inputColor (unflat x)) (inputSeed (unflat x)) (sideMasks (inputColor (unflat x)) (inputSeed (unflat x)) (inputPrim (unflat x)) a m) z.val 0)
      simp only [obs_marker]
      change Measurable (fun x:Cube InputIndex=>colorBit (decide (x (z.val,0)=1)))
      simp only [colorBit_read]
      exact measurable_pi_apply _
    · simpa [localSideMap,restrictField,sideObserved,inputSeed,readSeeds,unflat,Function.comp_def]
        using (measurable_pi_apply (z.val,1) : Measurable (fun x:Cube InputIndex=>x (z.val,1)))
  · intro p
    simpa [localSideMap,restrictField,sideObserved,Function.comp_def] using (hidden_input_meas a m (z.val,p)).comp unflat_meas

theorem localSideMap_factor (r a:Bool) (m:ℤ) :
    localSideMap r a m =
      (localSideMap r a m ∘ extendSide (idxSide r a m)) ∘ cutSet (idxSide r a m) := by
  funext x
  apply localSideMap_local
  intro p hp
  simp [extendSide,cutSet,hp]

theorem idxSide_disjoint (a:Bool) (m:ℤ) : Disjoint (idxSide false a m) (idxSide true a m) :=
  Set.disjoint_left.mpr fun p hp hq=>Set.disjoint_left.mp (sides_disjoint false a m) hp hq

theorem side_independent_fair (facts:FairProductFacts) (μ:Measure (Cube InputIndex))
    (h:Fair μ) (a:Bool) (m:ℤ) :
    IndependentMaps μ (localSideMap false a m) (localSideMap true a m) := by
  rw [localSideMap_factor false a m,localSideMap_factor true a m]
  exact independent_comp (facts.disjointLaw μ h _ _ (idxSide_disjoint a m))
    ((localSideMap_meas false a m).comp (extendSide_meas _))
    ((localSideMap_meas true a m).comp (extendSide_meas _))

theorem independent_pullback {Ω Ω' A B:Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace A] [MeasurableSpace B] {μ:Measure Ω} {T:Ω→Ω'} (hm:Measurable T)
    {f:Ω'→A} {g:Ω'→B} (hf:Measurable f) (hg:Measurable g)
    (hi:IndependentMaps (Measure.map T μ) f g) : IndependentMaps μ (f∘T) (g∘T) := by
  intro s t hs ht
  have h:=hi s t hs ht
  rw [Measure.map_apply hm ((hf hs).inter (hg ht)),Measure.map_apply hm (hf hs),
    Measure.map_apply hm (hg ht)] at h
  exact h

theorem rawSide_independent (facts:FairProductFacts) (μe μs:Measure (Cube Site))
    (μu:Measure (Cube Port)) (he:Fair μe) (hs:Fair μs) (hu:Fair μu) (a:Bool) (m:ℤ) :
    IndependentMaps (rawLaw μe μs μu)
      (restrictField (left a m)∘rawSide a m) (restrictField (right a m)∘rawSide a m) := by
  have h:=independent_pullback rawFlat_meas (localSideMap_meas false a m) (localSideMap_meas true a m)
    (side_independent_fair facts _ (rawFlat_fair facts μe μs μu he hs hu) a m)
  exact h

theorem halfspace_law (facts:FairProductFacts) (skew:SkewProductFact)
    (μe μs:Measure (Cube Site)) (μu:Measure (Cube Port))
    (he:Fair μe) (hs:Fair μs) (hu:Fair μu) (a:Bool) (m:ℤ) :
    IndependentMaps (Measure.map rawObserved (rawLaw μe μs μu))
      (restrictField (left a m)) (restrictField (right a m)) := by
  have hret:Measurable (rawRetarget a m):=measurable_fst.prodMk ((retargetInput_meas a m).comp pack_meas)
  have hi:=rawSide_independent facts μe μs μu he hs hu a m
  have hp:=rawRetarget_preserving facts skew μe μs μu he hs hu a m
  rw [←hp] at hi
  have hh:=independent_pullback hret ((restrictField_meas _).comp (rawSide_meas _ _))
    ((restrictField_meas _).comp (rawSide_meas _ _)) hi
  have heq:rawSide a m∘rawRetarget a m=rawObserved:=funext (rawSide_retarget a m)
  intro S T hS hT
  rw [Measure.map_apply rawObserved_meas ((restrictField_meas _ hS).inter (restrictField_meas _ hT)),
    Measure.map_apply rawObserved_meas (restrictField_meas _ hS),Measure.map_apply rawObserved_meas (restrictField_meas _ hT)]
  have heqL:(restrictField (left a m)∘rawSide a m)∘rawRetarget a m=restrictField (left a m)∘rawObserved:=by rw [Function.comp_assoc,heq]
  have heqR:(restrictField (right a m)∘rawSide a m)∘rawRetarget a m=restrictField (right a m)∘rawObserved:=by rw [Function.comp_assoc,heq]
  rw [heqL,heqR] at hh
  exact hh S T hS hT

end Burton
