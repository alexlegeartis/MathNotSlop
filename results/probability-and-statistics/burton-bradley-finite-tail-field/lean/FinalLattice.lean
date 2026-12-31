import Higher
namespace Burton
open MeasureTheory Set
open scoped ENNReal
set_option warn.classDefReducibility false

/-- Fubini's elementary skew-product consequence, proved here using the
cached product-measure integration theorem rather than leaving another
typed premise in the final answer. -/
theorem skewProduct : SkewProductFact := by
  intro A B _ _ μ ν hμ hν T hT h
  letI : IsProbabilityMeasure μ:=⟨hμ⟩
  letI : IsProbabilityMeasure ν:=⟨hν⟩
  let f:A×B→A×B:=fun p=>(p.1,T p)
  have hf:Measurable f:=measurable_fst.prodMk hT
  change Measure.map f (μ.prod ν)=μ.prod ν
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hf hs,Measure.prod_apply (hf hs),Measure.prod_apply hs]
  apply lintegral_congr
  intro a
  have ha:Measurable (fun b=>T (a,b)):=hT.comp (measurable_const.prodMk measurable_id)
  have hm:MeasurableSet (Prod.mk a ⁻¹' s):=measurable_prodMk_left hs
  have he:=congrArg (fun m:Measure B=>m (Prod.mk a ⁻¹' s)) (h a)
  rw [Measure.map_apply ha hm] at he
  exact he

abbrev Lattice (d:ℕ) := Fin d→ℤ
abbrev Field (d:ℕ) := Lattice d→State

def renameField (k:ℕ) (X:Whole k) : Field (2+k) := fun z=>X ((latticeEquiv k).symm z)
theorem renameField_meas (k:ℕ) : Measurable (renameField k):=
  measurable_pi_lambda _ fun _=>measurable_pi_apply _
def latPush {d:ℕ} (t:Lattice d) (X:Field d) : Field d := fun z=>X (z-t)
theorem latPush_meas {d:ℕ} (t:Lattice d) : Measurable (latPush t):=
  measurable_pi_lambda _ fun _=>measurable_pi_apply _

theorem latticeEquiv_sub (k:ℕ) (x y:SiteD k) :
    latticeEquiv k (x-y)=latticeEquiv k x-latticeEquiv k y := by
  apply eq_sub_of_add_eq
  rw [←latticeEquiv_add,sub_add_cancel]

theorem latticeEquiv_symm_sub (k:ℕ) (x y:Lattice (2+k)) :
    (latticeEquiv k).symm (x-y)=(latticeEquiv k).symm x-(latticeEquiv k).symm y := by
  apply (latticeEquiv k).injective
  simp [latticeEquiv_sub]

def latLeft {d:ℕ} (i:Fin d) (m:ℤ) : Set (Lattice d):={z|z i≤m}
def latRight {d:ℕ} (i:Fin d) (m:ℤ) : Set (Lattice d):={z|m+2≤z i}
def latRestrict {d:ℕ} (S:Set (Lattice d)) (X:Field d) : S→State:=fun z=>X z.val
theorem latRestrict_meas {d:ℕ} (S:Set (Lattice d)) : Measurable (latRestrict S):=
  measurable_pi_lambda _ fun _=>measurable_pi_apply _

theorem lat_stationary {k:ℕ} {μ:Measure (Whole k)} (H:WholeAnswer k μ) (t:Lattice (2+k)) :
    Measure.map (latPush t) (Measure.map (renameField k) μ)=Measure.map (renameField k) μ := by
  rw [Measure.map_map (latPush_meas t) (renameField_meas k)]
  have he:latPush t∘renameField k=renameField k∘wholePush ((latticeEquiv k).symm t):=by
    funext X z
    exact congrArg X (latticeEquiv_symm_sub k z t)
  rw [he,←Measure.map_map (renameField_meas k) (wholePush_meas _),H.stationary]

theorem lat_halfspace {k:ℕ} {μ:Measure (Whole k)} (H:WholeAnswer k μ)
    (i:Fin (2+k)) (m:ℤ) :
    IndependentMaps (Measure.map (renameField k) μ) (latRestrict (latLeft i m))
      (latRestrict (latRight i m)) := by
  let e:=latticeEquiv k
  let F:(leftD i m→State)→(latLeft i m→State):=fun X z=>
    X ⟨e.symm z.val,by
      change e (e.symm z.val) i≤m
      rw [e.apply_symm_apply]
      exact z.property⟩
  let G:(rightD i m→State)→(latRight i m→State):=fun X z=>
    X ⟨e.symm z.val,by
      change m+2≤e (e.symm z.val) i
      rw [e.apply_symm_apply]
      exact z.property⟩
  have hF:Measurable F:=measurable_pi_lambda _ fun _=>measurable_pi_apply _
  have hG:Measurable G:=measurable_pi_lambda _ fun _=>measurable_pi_apply _
  apply independent_pushforward (renameField_meas k) (latRestrict_meas _) (latRestrict_meas _)
  exact independent_comp (H.halfspace i m) hF hG

def latExterior {d:ℕ} (F:Finset (Lattice d)) : MeasurableSpace (Field d) :=
  MeasurableSpace.comap (latRestrict {p|p∉F}) inferInstance
def latTail (d:ℕ) : MeasurableSpace (Field d) := ⨅F:Finset (Lattice d),latExterior F

def backField (k:ℕ) (X:Field (2+k)) : Whole k := fun z=>X (latticeEquiv k z)
theorem backField_meas (k:ℕ) : Measurable (backField k):=
  measurable_pi_lambda _ fun _=>measurable_pi_apply _
theorem back_rename (k:ℕ) : backField k∘renameField k=id:=by
  funext X z; simp [backField,renameField]

/-- Pull the raw tail along the actual lattice identification. -/
theorem backTail (k:ℕ) :
    @Measurable (Field (2+k)) (Whole k) (latTail (2+k)) (wholeTailSigma k) (backField k) := by
  apply Measurable.of_comap_le
  unfold latTail
  apply le_iInf
  intro G
  classical
  let F:=G.image (latticeEquiv k).symm
  have hmem(z:SiteD k):latticeEquiv k z∈G↔z∈F:=by
    constructor
    · intro hz
      exact Finset.mem_image.mpr ⟨latticeEquiv k z,hz,(latticeEquiv k).symm_apply_apply z⟩
    · intro hz
      obtain ⟨w,hw,heq⟩:=Finset.mem_image.mp hz
      rw [←heq,(latticeEquiv k).apply_symm_apply]
      exact hw
  let r:({p:Lattice (2+k)//p∉G}→State)→({p:SiteD k//p∉F}→State):=
    fun X z=>X ⟨latticeEquiv k z.val,fun h=>z.property ((hmem z.val).1 h)⟩
  have hr:Measurable r:=measurable_pi_lambda _ fun _=>measurable_pi_apply _
  have he:wholeRestrict {p|p∉F} ∘ backField k =r∘latRestrict {p|p∉G}:=rfl
  have h₀:wholeTailSigma k≤wholeExteriorSigma F:=iInf_le _ _
  apply (MeasurableSpace.comap_mono h₀).trans
  change MeasurableSpace.comap (backField k) (MeasurableSpace.comap (wholeRestrict {p|p∉F}) _) ≤latExterior G
  rw [MeasurableSpace.comap_comp,he]
  exact (hr.comp (comap_measurable _)).comap_le

/-- One distributional statement, all coordinates jointly represented
by a random field measurable in the intersection of raw exterior
sigma fields. -/
structure LatticeAnswer (d:ℕ) (μ:Measure (Field d)) : Prop where
  probability : μ univ=1
  stationary : ∀t:Lattice d,Measure.map (latPush t) μ=μ
  halfspace : ∀i:Fin d,∀m:ℤ,IndependentMaps μ (latRestrict (latLeft i m)) (latRestrict (latRight i m))
  tail_deterministic : ∃Y:Field d→Field d,
    @Measurable (Field d) (Field d) (latTail d) inferInstance Y ∧ ∀ᵐX∂μ,Y X=X
  fair_marker : ∀z:Lattice d,μ {X|X z 0=1}=1/2

theorem wholeTail_le_default (k:ℕ) : wholeTailSigma k≤(inferInstance:MeasurableSpace (Whole k)) :=
  (iInf_le wholeExteriorSigma ∅).trans (wholeRestrict_meas _).comap_le

theorem latticeAnswer_of_whole {k:ℕ} {μ:Measure (Whole k)} (H:WholeAnswer k μ) :
    LatticeAnswer (2+k) (Measure.map (renameField k) μ) := by
  refine ⟨?_,lat_stationary H,lat_halfspace H,?_,?_⟩
  · rw [Measure.map_apply (renameField_meas k) MeasurableSet.univ]
    simpa using H.probability
  · classical
    choose Y hY hae using H.tail_deterministic
    let e:=latticeEquiv k
    let ν:=Measure.map (renameField k) μ
    let V:Field (2+k)→Field (2+k):=fun X z b=>Y (e.symm z) b (backField k X)
    have hV:@Measurable (Field (2+k)) (Field (2+k)) (latTail (2+k)) inferInstance V:=by
      apply Measurable.of_comap_le
      change MeasurableSpace.comap V (⨆z:Lattice (2+k),MeasurableSpace.comap (fun X:Field (2+k)=>X z)
        (⨆b:Fin 9,MeasurableSpace.comap (fun u:State=>u b) inferInstance)) ≤latTail (2+k)
      rw [MeasurableSpace.comap_iSup]
      apply iSup_le
      intro z
      rw [MeasurableSpace.comap_comp,MeasurableSpace.comap_iSup]
      apply iSup_le
      intro b
      rw [MeasurableSpace.comap_comp]
      exact ((hY (e.symm z) b).comp (backTail k)).comap_le
    refine ⟨V,hV,?_⟩
    have hYm (p:SiteD k) (b:Fin 9):Measurable (Y p b):=
      Measurable.of_comap_le ((hY p b).comap_le.trans (wholeTail_le_default k))
    have hV' : Measurable V:=measurable_pi_lambda _ fun z=>measurable_pi_lambda _ fun b=>
      (hYm (e.symm z) b).comp (backField_meas k)
    have hBit (z:Lattice (2+k)) (b:Fin 9):∀ᵐX∂ν,V X z b=X z b:=by
      have hme : MeasurableSet {X:Field (2+k)|V X z b=X z b}:=
        measurableSet_eq_fun
          ((measurable_pi_apply b).comp ((measurable_pi_apply z).comp hV'))
          ((measurable_pi_apply b).comp (measurable_pi_apply z))
      change ∀ᵐX∂Measure.map (renameField k) μ,V X z b=X z b
      rw [ae_map_iff (renameField_meas k).aemeasurable hme]
      filter_upwards [hae (e.symm z) b] with X hx
      change Y (e.symm z) b (backField k (renameField k X))=X (e.symm z) b
      have he:backField k (renameField k X)=X:=congrFun (back_rename k) X
      rwa [he]
    have hall:∀ᵐX∂ν,∀z:Lattice (2+k),∀b:Fin 9,V X z b=X z b :=
      ae_all_iff.mpr (fun z=>ae_all_iff.mpr (hBit z))
    filter_upwards [hall] with X hx
    exact funext fun z=>funext (hx z)
  · intro z
    have hm:MeasurableSet {X:Field (2+k)|X z 0=1}:=
      ((measurable_pi_apply 0).comp (measurable_pi_apply z)) (measurableSet_singleton 1)
    rw [Measure.map_apply (renameField_meas k) hm]
    exact H.fair_marker ((latticeEquiv k).symm z)

/-- The literal finite-state part of Burton's Question 10, for every
dimension at least two. The law is on the integer lattice itself,
and its full field has a raw-tail measurable version. -/
theorem burton_question10 (facts:FairProductFacts) (rsw:RSWFact) (copy:CopiesFact)
    (d:ℕ) (hd:2≤d) : ∃μ:Measure (Field d),LatticeAnswer d μ ∧ Fintype.card State=512 := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hd
  obtain ⟨μ,H⟩:=burton_finite_state facts skewProduct rsw copy k
  exact ⟨Measure.map (renameField k) μ,latticeAnswer_of_whole H,state_card⟩

end Burton
