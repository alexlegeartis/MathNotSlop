import PlaneLaw
namespace Burton
open MeasureTheory Set
open scoped ENNReal

/-- Precisely the classical critical triangular-lattice percolation
corollary of RSW (Werner, §1.4, Lemma 1.2 and Corollary 1.2).
It concerns only the iid marker bits, not any constructed masks,
their stationarity, their independence, or their reconstruction. -/
def RSWFact : Prop :=
  ∀ μ:Measure (Cube Site),Fair μ→
    ∀ᵐx∂μ, RSWGood (fun z=>decide (x z=1))

def shiftRaw (t:Site) (r:Raw) : Raw :=
  ((push t r.1.1,push t r.1.2),pushMask t r.2)
theorem push_meas (t:Site) {A:Type} [MeasurableSpace A] :
    Measurable (@push A t) :=
  measurable_pi_lambda _ fun _=>measurable_pi_apply _
theorem pushMask_meas (t:Site) : Measurable (pushMask t) :=
  measurable_pi_lambda _ fun _=>measurable_pi_apply _
theorem shiftRaw_meas (t:Site) : Measurable (shiftRaw t) :=
  (((push_meas t).comp (measurable_fst.comp measurable_fst)).prodMk
    ((push_meas t).comp (measurable_snd.comp measurable_fst))).prodMk
    ((pushMask_meas t).comp measurable_snd)

theorem shiftRaw_preserving (facts:FairProductFacts)
    (μe μs:Measure (Cube Site)) (μu:Measure (Cube Port))
    (he:Fair μe) (hs:Fair μs) (hu:Fair μu) (t:Site) :
    Measure.map (shiftRaw t) (rawLaw μe μs μu)=rawLaw μe μs μu := by
  letI : IsProbabilityMeasure μe:=⟨he.1⟩
  letI : IsProbabilityMeasure μs:=⟨hs.1⟩
  letI : IsProbabilityMeasure μu:=⟨hu.1⟩
  have hep:Measure.map (push t) μe=μe:=
    facts.uniqueLaw _ _ (facts.renameLaw (tau t) μe he) he
  have hsp:Measure.map (push t) μs=μs:=
    facts.uniqueLaw _ _ (facts.renameLaw (tau t) μs hs) hs
  have hup:Measure.map (pushMask t) μu=μu:=
    facts.uniqueLaw _ _ (facts.renameLaw (tauPort t) μu hu) hu
  change Measure.map (Prod.map (Prod.map (push t) (push t)) (pushMask t)) ((μe.prod μs).prod μu)=_
  rw [←Measure.map_prod_map (μe.prod μs) μu ((push_meas t).prodMap (push_meas t)) (pushMask_meas t)]
  rw [←Measure.map_prod_map μe μs (push_meas t) (push_meas t),hep,hsp,hup]
  rfl

theorem rawObserved_shift (t:Site) (r:Raw) : rawObserved (shiftRaw t r)=push t (rawObserved r) := by
  unfold rawObserved
  simp only [pack_color,pack_seedFun,pack_primFun]
  have hcolor : (fun z=>decide ((shiftRaw t r).1.1 z=1))=push t (fun z=>decide (r.1.1 z=1)):=rfl
  rw [hcolor]
  funext z b
  obtain ⟨w,rfl⟩:=(tau t).surjective z
  exact (observed_tau t _ _ _ w b).trans (by simp)

theorem planar_stationary (facts:FairProductFacts) (μe μs:Measure (Cube Site)) (μu:Measure (Cube Port))
    (he:Fair μe) (hs:Fair μs) (hu:Fair μu) (t:Site) :
    Measure.map (push t) (Measure.map rawObserved (rawLaw μe μs μu))=
      Measure.map rawObserved (rawLaw μe μs μu) := by
  rw [Measure.map_map (push_meas t) rawObserved_meas]
  have h:(push t)∘rawObserved=rawObserved∘shiftRaw t:=funext fun r=>(rawObserved_shift t r).symm
  rw [h,←Measure.map_map rawObserved_meas (shiftRaw_meas t),
    shiftRaw_preserving facts μe μs μu he hs hu]

theorem ae_seed_success (facts:FairProductFacts) (μs:Measure (Cube Site)) (hs:Fair μs)
    (η:Color) (h:GoodColor η) (F:Finset Site) (z:F) (b:Fin 9) :
    ∀ᵐξ∂μs,∃C:Finset Site,Cluster η C ∧ RecoveryGeometry F C ∧ UnitRow ξ C F z.val b := by
  obtain ⟨C,hC,hinj⟩:=disjoint_bank_family F h
  have hpat:=facts.patternOccurs μs hs (fun q:ℕ×(F×Fin 9)=>bank (C q.1) F q.2)
    hinj (fun p=>if p=(z,b) then 1 else 0)
  filter_upwards [hpat] with ξ hξ
  obtain ⟨n,hn⟩:=hξ
  exact ⟨C n,(hC n).1,(hC n).2,unitRow_from_bank (hC n).2 z b hn⟩

theorem decode_ae_raw (facts:FairProductFacts) (rsw:RSWFact)
    (μe μs:Measure (Cube Site)) (μu:Measure (Cube Port))
    (he:Fair μe) (hs:Fair μs) (hu:Fair μu)
    (F:Finset Site) (z:F) (b:Fin 9) :
    ∀ᵐr∂rawLaw μe μs μu,decode (rawObserved r) F z.val b=rawObserved r z.val b := by
  letI : IsProbabilityMeasure μe:=⟨he.1⟩
  letI : IsProbabilityMeasure μs:=⟨hs.1⟩
  letI : IsProbabilityMeasure μu:=⟨hu.1⟩
  have hme : MeasurableSet {r:Raw | decode (rawObserved r) F z.val b=rawObserved r z.val b}:=
    measurableSet_eq_fun ((decode_measurable F z.val b).comp rawObserved_meas)
      ((measurable_input_bit z.val b).comp rawObserved_meas)
  rw [rawLaw,Measure.ae_prod_iff_ae_ae hme]
  -- Use the measurable outer event supplied by Fubini, rather than
  -- declaring the existence-of-a-good-bank predicate measurable.
  have hm_outer : MeasurableSet {l:Cube Site×Cube Site | ∀ᵐu∂μu,
      decode (rawObserved (l,u)) F z.val b=rawObserved (l,u) z.val b}:=by
    simp only [ae_iff]
    exact measurableSet_eq_fun (measurable_measure_prodMk_left hme.compl) measurable_const
  rw [Measure.ae_prod_iff_ae_ae hm_outer]
  filter_upwards [rsw μe he] with e h
  have good:=good_from_RSW h
  filter_upwards [ae_seed_success facts μs hs _ good F z b] with ξ hc
  apply Filter.Eventually.of_forall
  intro u
  simpa [rawObserved,pack_color,pack_seedFun,pack_primFun] using
    decode_actual (fun w=>decide (e w=1)) ξ u F z.val b z.property hc

noncomputable def planarLaw (μe μs:Measure (Cube Site)) (μu:Measure (Cube Port)) : Measure Observed :=
  Measure.map rawObserved (rawLaw μe μs μu)

theorem decode_ae_law (facts:FairProductFacts) (rsw:RSWFact)
    (μe μs:Measure (Cube Site)) (μu:Measure (Cube Port))
    (he:Fair μe) (hs:Fair μs) (hu:Fair μu)
    (F:Finset Site) (z:F) (b:Fin 9) :
    ∀ᵐX∂planarLaw μe μs μu,decode X F z.val b=X z.val b := by
  have hm : MeasurableSet {X:Observed|decode X F z.val b=X z.val b}:=
    measurableSet_eq_fun (decode_measurable F z.val b) (measurable_input_bit z.val b)
  rw [planarLaw,ae_map_iff rawObserved_meas.aemeasurable hm]
  exact decode_ae_raw facts rsw μe μs μu he hs hu F z b

theorem planar_tail (facts:FairProductFacts) (rsw:RSWFact)
    (μe μs:Measure (Cube Site)) (μu:Measure (Cube Port))
    (he:Fair μe) (hs:Fair μs) (hu:Fair μu) (z:Site) (b:Fin 9) :
    ∀ᵐX∂planarLaw μe μs μu,tailRead X z b=X z b := by
  have hh (n:ℕ) : ∀ᵐX∂planarLaw μe μs μu,z∈exhaust n→decode X (exhaust n) z b=X z b := by
    by_cases hz:z∈exhaust n
    · filter_upwards [decode_ae_law facts rsw μe μs μu he hs hu (exhaust n) ⟨z,hz⟩ b] with X h
      exact fun _=>h
    · exact Filter.Eventually.of_forall fun _ h=>False.elim (hz h)
  have hall:=ae_all_iff.mpr hh
  filter_upwards [hall] with X h
  exact tailRead_correct X z b h

/-- Every planar site retains the fair marker as its first coordinate
and has at most 2^9 possible states. -/
theorem planar_nondegenerate (μe μs:Measure (Cube Site)) (μu:Measure (Cube Port))
    (he:Fair μe) (hs:Fair μs) (hu:Fair μu) (z:Site) :
    planarLaw μe μs μu {X|X z 0=1}=1/2 := by
  letI : IsProbabilityMeasure μe:=⟨he.1⟩
  letI : IsProbabilityMeasure μs:=⟨hs.1⟩
  letI : IsProbabilityMeasure μu:=⟨hu.1⟩
  rw [planarLaw,Measure.map_apply rawObserved_meas (by
    exact measurable_input_bit z 0 (measurableSet_singleton 1))]
  have hset : rawObserved ⁻¹' {X|X z 0=1}=
      ({x:Cube Site|x z=1}×ˢ (univ:Set (Cube Site))) ×ˢ (univ:Set (Cube Port)):=by
    ext r
    simp [rawObserved,observed,pack_color,colorBit_read]
  rw [hset,rawLaw,Measure.prod_prod,Measure.prod_prod,hs.1,hu.1,mul_one,mul_one]
  have heq : {x:Cube Site|x z=1}=cylinder {z} (fun _=>1):=by
    ext x; simp [cylinder,cut,funext_iff]
  rw [heq,he.2]
  simp

structure PlaneAnswer (μ:Measure Observed) : Prop where
  probability : μ univ=1
  stationary : ∀t:Site,Measure.map (push t) μ=μ
  halfspace : ∀a:Bool,∀m:ℤ,IndependentMaps μ (restrictField (left a m)) (restrictField (right a m))
  tail_deterministic : ∀z:Site,∀b:Fin 9,∃Y:Observed→Bit,
    @Measurable Observed Bit tailSigma _ Y ∧ ∀ᵐX∂μ,Y X=X z b
  fair_marker : ∀z:Site, μ {X|X z 0=1}=1/2

theorem plane_answer (facts:FairProductFacts) (skew:SkewProductFact) (rsw:RSWFact) :
    ∃μ:Measure Observed,PlaneAnswer μ := by
  obtain ⟨μe,he⟩:=facts.existsLaw Site
  obtain ⟨μs,hs⟩:=facts.existsLaw Site
  obtain ⟨μu,hu⟩:=facts.existsLaw Port
  letI : IsProbabilityMeasure μe:=⟨he.1⟩
  letI : IsProbabilityMeasure μs:=⟨hs.1⟩
  letI : IsProbabilityMeasure μu:=⟨hu.1⟩
  refine ⟨planarLaw μe μs μu,?_,planar_stationary facts μe μs μu he hs hu,
    halfspace_law facts skew μe μs μu he hs hu,?_,planar_nondegenerate μe μs μu he hs hu⟩
  · rw [planarLaw,Measure.map_apply rawObserved_meas MeasurableSet.univ]
    simp [rawLaw]
  · intro z b
    exact ⟨fun X=>tailRead X z b,tailRead_meas z b,planar_tail facts rsw μe μs μu he hs hu z b⟩

theorem state_card : Fintype.card State=512 := by decide +kernel

end Burton
