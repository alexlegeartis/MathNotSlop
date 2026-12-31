import PlaneTheorem
namespace Burton
set_option warn.classDefReducibility false
open MeasureTheory Set
open scoped ENNReal

/-- Countable iid copies of an arbitrary plane law. The exact product
properties below are the usual cylinder consequences of countable
product measure existence and uniqueness (not additional assumptions
about the Burton field). -/
structure Copies (I:Type) [Countable I] (μ:Measure Observed) where
  law : Measure (I→Observed)
  probability : law univ=1
  marginal : ∀ i:I,Measure.map (fun x:I→Observed=>x i) law=μ
  invariant : ∀e:I≃I,∀f:Observed→Observed,Measurable f→Measure.map f μ=μ→
    Measure.map (fun x:I→Observed=>fun i=>f (x (e i))) law=law
  disjoint : ∀S T:Set I,Disjoint S T→
    IndependentMaps law (fun x:I→Observed=>fun i:S=>x i.val) (fun x:I→Observed=>fun i:T=>x i.val)
  splitPairs : ∀(A B:Type) [MeasurableSpace A] [MeasurableSpace B],
    ∀ f:Observed→A,∀g:Observed→B,Measurable f→Measurable g→IndependentMaps μ f g→
    IndependentMaps law (fun x:I→Observed=>fun i=>f (x i)) (fun x:I→Observed=>fun i=>g (x i))

def CopiesFact : Prop := ∀(I:Type) [Countable I],∀μ:Measure Observed,μ univ=1→Nonempty (Copies I μ)

abbrev Slice (k:ℕ) := Fin k→ℤ
abbrev SiteD (k:ℕ) := Site×Slice k
abbrev Whole (k:ℕ) := SiteD k→State

def coordD {k:ℕ} (i:Fin (2+k)) (x:SiteD k) : ℤ :=
  Fin.addCases (m:=2) (n:=k) (motive:=fun _=>ℤ)
    (fun j=>if j.val=0 then x.1.1 else x.1.2) x.2 i

def latticeEquiv (k:ℕ) : SiteD k≃(Fin (2+k)→ℤ) where
  toFun x:=fun i=>coordD i x
  invFun x:=((x (Fin.castAdd k 0),x (Fin.castAdd k 1)),fun i=>x (Fin.natAdd 2 i))
  left_inv x:=by rcases x with ⟨⟨a,b⟩,s⟩; simp [coordD]
  right_inv x:=by
    funext i
    refine Fin.addCases (m:=2) (n:=k) ?_ ?_ i
    · intro j; fin_cases j <;> simp [coordD]
    · intro j; simp [coordD]

theorem latticeEquiv_add (k:ℕ) (x y:SiteD k) :
    latticeEquiv k (x+y)=latticeEquiv k x+latticeEquiv k y := by
  funext i
  refine Fin.addCases (m:=2) (n:=k) ?_ ?_ i
  · intro j; fin_cases j <;> simp [latticeEquiv,coordD]
  · intro j; simp [latticeEquiv,coordD]

def curryField {k:ℕ} (x:Slice k→Observed) : Whole k := fun p=>x p.2 p.1
theorem curryField_meas {k:ℕ} : Measurable (@curryField k) :=
  measurable_pi_lambda _ fun p=>(measurable_pi_apply p.1).comp (measurable_pi_apply p.2)

def sliceRead {k:ℕ} (s:Slice k) (X:Whole k) : Observed := fun z=>X (z,s)
theorem sliceRead_meas {k:ℕ} (s:Slice k) : Measurable (sliceRead s) :=
  measurable_pi_lambda _ fun _=>measurable_pi_apply _

def wholePush {k:ℕ} (t:SiteD k) (X:Whole k) : Whole k := fun z=>X (z-t)
theorem wholePush_meas {k:ℕ} (t:SiteD k) : Measurable (wholePush t) :=
  measurable_pi_lambda _ fun _=>measurable_pi_apply _

def sliceTranslate {k:ℕ} (s:Slice k) : Slice k≃Slice k where
  toFun x:=x-s
  invFun x:=x+s
  left_inv x:=by simp
  right_inv x:=by simp

noncomputable def wholeLaw {k:ℕ} {μ:Measure Observed} (C:Copies (Slice k) μ) : Measure (Whole k) :=
  Measure.map curryField C.law

theorem whole_stationary {k:ℕ} {μ:Measure Observed} (h:PlaneAnswer μ) (C:Copies (Slice k) μ) (t:SiteD k) :
    Measure.map (wholePush t) (wholeLaw C)=wholeLaw C := by
  rw [wholeLaw,Measure.map_map (wholePush_meas t) curryField_meas]
  let e:=sliceTranslate t.2
  let f:Observed→Observed:=push t.1
  have he:wholePush t∘curryField=curryField∘(fun x:Slice k→Observed=>fun i=>f (x (e i))):=rfl
  have hm:Measurable (fun x:Slice k→Observed=>fun i=>f (x (e i))) :=
    measurable_pi_lambda _ fun _=>(push_meas t.1).comp (measurable_pi_apply _)
  rw [he,←Measure.map_map curryField_meas hm,C.invariant e f (push_meas t.1) (h.stationary t.1)]

def leftD {k:ℕ} (i:Fin (2+k)) (m:ℤ) : Set (SiteD k) := {z|coordD i z≤m}
def rightD {k:ℕ} (i:Fin (2+k)) (m:ℤ) : Set (SiteD k) := {z|m+2≤coordD i z}
def wholeRestrict {k:ℕ} (S:Set (SiteD k)) (X:Whole k) : S→State := fun z=>X z.val
theorem wholeRestrict_meas {k:ℕ} (S:Set (SiteD k)) : Measurable (wholeRestrict S):=
  measurable_pi_lambda _ fun _=>measurable_pi_apply _

/-- Pull an independence assertion along a measurable map to its
pushforward law. -/
theorem independent_pushforward {Ω Ω' A B:Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace A] [MeasurableSpace B] {μ:Measure Ω} {T:Ω→Ω'} (hm:Measurable T)
    {f:Ω'→A} {g:Ω'→B} (hf:Measurable f) (hg:Measurable g)
    (hi:IndependentMaps μ (f∘T) (g∘T)) : IndependentMaps (Measure.map T μ) f g := by
  intro s t hs ht
  rw [Measure.map_apply hm ((hf hs).inter (hg ht)),Measure.map_apply hm (hf hs),Measure.map_apply hm (hg ht)]
  exact hi s t hs ht

/-- Coordinate halfspaces in the planar directions use the independent
pair of restrictions in every jointly independent slice. -/
theorem whole_plane_indep {k:ℕ} {μ:Measure Observed} (h:PlaneAnswer μ)
    (C:Copies (Slice k) μ) (j:Fin 2) (m:ℤ) :
    IndependentMaps (wholeLaw C) (wholeRestrict (leftD (Fin.castAdd k j) m))
       (wholeRestrict (rightD (Fin.castAdd k j) m)) := by
  let a:Bool:=decide (j.val=1)
  have hc (z:SiteD k) : coordD (Fin.castAdd k j) z=coord a z.1:=by
    fin_cases j <;> simp [coordD,coord,a]
  let f:=restrictField (left a m)
  let g:=restrictField (right a m)
  have hi:=C.splitPairs _ _ f g (restrictField_meas _) (restrictField_meas _) (h.halfspace a m)
  let F:(Slice k→(left a m→State))→(leftD (Fin.castAdd k j) m→State):=fun x z=>
    x z.val.2 ⟨z.val.1,by change coord a z.val.1≤m; rw [←hc]; exact z.property⟩
  let G:(Slice k→(right a m→State))→(rightD (Fin.castAdd k j) m→State):=fun x z=>
    x z.val.2 ⟨z.val.1,by change m+2≤coord a z.val.1; rw [←hc]; exact z.property⟩
  have hF:Measurable F:=measurable_pi_lambda _ fun _=>(measurable_pi_apply _).comp (measurable_pi_apply _)
  have hG:Measurable G:=measurable_pi_lambda _ fun _=>(measurable_pi_apply _).comp (measurable_pi_apply _)
  have h' := independent_comp hi hF hG
  apply independent_pushforward curryField_meas (wholeRestrict_meas _) (wholeRestrict_meas _)
  exact h'

/-- Other coordinate halfspaces involve disjoint sets of whole
independent slices. -/
theorem whole_slice_indep {k:ℕ} {μ:Measure Observed}
    (C:Copies (Slice k) μ) (j:Fin k) (m:ℤ) :
    IndependentMaps (wholeLaw C) (wholeRestrict (leftD (Fin.natAdd 2 j) m))
       (wholeRestrict (rightD (Fin.natAdd 2 j) m)) := by
  let S:Set (Slice k):={x|x j≤m}
  let T:Set (Slice k):={x|m+2≤x j}
  have hST:Disjoint S T:=Set.disjoint_left.mpr (by intro x hx hy; change x j≤m at hx; change m+2≤x j at hy; omega)
  let F:(S→Observed)→(leftD (Fin.natAdd 2 j) m→State):=fun x z=>
    x ⟨z.val.2,by simpa [S,leftD,coordD] using z.property⟩ z.val.1
  let G:(T→Observed)→(rightD (Fin.natAdd 2 j) m→State):=fun x z=>
    x ⟨z.val.2,by simpa [T,rightD,coordD] using z.property⟩ z.val.1
  have hF:Measurable F:=measurable_pi_lambda _ fun _=>(measurable_pi_apply _).comp (measurable_pi_apply _)
  have hG:Measurable G:=measurable_pi_lambda _ fun _=>(measurable_pi_apply _).comp (measurable_pi_apply _)
  apply independent_pushforward curryField_meas (wholeRestrict_meas _) (wholeRestrict_meas _)
  exact independent_comp (C.disjoint S T hST) hF hG

theorem whole_halfspace {k:ℕ} {μ:Measure Observed} (h:PlaneAnswer μ)
    (C:Copies (Slice k) μ) (i:Fin (2+k)) (m:ℤ) :
    IndependentMaps (wholeLaw C) (wholeRestrict (leftD i m)) (wholeRestrict (rightD i m)) := by
  refine Fin.addCases (m:=2) (n:=k) ?_ ?_ i
  · exact fun j=>whole_plane_indep h C j m
  · exact fun j=>whole_slice_indep C j m

def wholeExteriorSigma {k:ℕ} (F:Finset (SiteD k)) : MeasurableSpace (Whole k) :=
  MeasurableSpace.comap (wholeRestrict {p|p∉F}) inferInstance
def wholeTailSigma (k:ℕ) : MeasurableSpace (Whole k) := ⨅F:Finset (SiteD k),wholeExteriorSigma F

def pullDeletion {k:ℕ} (F:Finset (SiteD k)) (s:Slice k) : Finset Site :=
  (F.filter fun p=>p.2=s).image Prod.fst
theorem mem_pullDeletion {k:ℕ} (F:Finset (SiteD k)) (s:Slice k) (z:Site) :
    z∈pullDeletion F s↔(z,s)∈F := by
  constructor
  · intro hz
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hz
    obtain ⟨hp',he⟩:=Finset.mem_filter.mp hp
    rw [←he]
    simpa using hp'
  · intro hz
    exact Finset.mem_image.mpr ⟨(z,s),Finset.mem_filter.mpr ⟨hz,rfl⟩,rfl⟩

/-- A slice's actual raw tail sigma field is carried into the full
raw tail. For each deletion only the finite pullback along that
slice is required. -/
theorem slice_tail_meas {k:ℕ} (s:Slice k) :
    @Measurable (Whole k) Observed (wholeTailSigma k) tailSigma (sliceRead s) := by
  apply Measurable.of_comap_le
  unfold wholeTailSigma
  apply le_iInf
  intro F
  have htail:tailSigma≤exteriorSigma (pullDeletion F s):=iInf_le _ _
  have hmap:MeasurableSpace.comap (sliceRead s) (exteriorSigma (pullDeletion F s))≤wholeExteriorSigma F:=by
    let G:=pullDeletion F s
    let cut:=wholeRestrict {p:SiteD k|p∉F}
    let rst:( {p:SiteD k//p∉F}→State)→({z:Site//z∉G}→State):=fun X z=>
      X ⟨(z.val,s),fun h=>z.property ((mem_pullDeletion F s z.val).2 h)⟩
    have hr:Measurable rst:=measurable_pi_lambda _ fun _=>measurable_pi_apply _
    have he:exteriorCut G∘sliceRead s=rst∘cut:=rfl
    change MeasurableSpace.comap (sliceRead s) (MeasurableSpace.comap (exteriorCut G) _) ≤wholeExteriorSigma F
    rw [MeasurableSpace.comap_comp,he]
    exact (hr.comp (comap_measurable cut)).comap_le
  exact (MeasurableSpace.comap_mono htail).trans hmap

theorem whole_marginal {k:ℕ} {μ:Measure Observed} (C:Copies (Slice k) μ) (s:Slice k) :
    Measure.map (sliceRead s) (wholeLaw C)=μ := by
  rw [wholeLaw,Measure.map_map (sliceRead_meas s) curryField_meas]
  exact C.marginal s

theorem tailSigma_le_default : tailSigma≤(inferInstance:MeasurableSpace Observed) := by
  exact (iInf_le exteriorSigma ∅).trans (measurable_pi_lambda _ fun _=>measurable_pi_apply _).comap_le

structure WholeAnswer (k:ℕ) (ν:Measure (Whole k)) : Prop where
  probability : ν univ=1
  stationary : ∀t:SiteD k,Measure.map (wholePush t) ν=ν
  halfspace : ∀i:Fin (2+k),∀m:ℤ,IndependentMaps ν (wholeRestrict (leftD i m)) (wholeRestrict (rightD i m))
  tail_deterministic : ∀z:SiteD k,∀b:Fin 9,∃Y:Whole k→Bit,
    @Measurable (Whole k) Bit (wholeTailSigma k) _ Y ∧ ∀ᵐX∂ν,Y X=X z b
  fair_marker : ∀z:SiteD k,ν {X|X z 0=1}=1/2

theorem whole_answer_from_plane {k:ℕ} {μ:Measure Observed}
    (h:PlaneAnswer μ) (copy:CopiesFact) : ∃ν:Measure (Whole k),WholeAnswer k ν := by
  obtain ⟨C⟩:=copy (Slice k) μ h.probability
  refine ⟨wholeLaw C,?_,whole_stationary h C,whole_halfspace h C,?_,?_⟩
  · rw [wholeLaw,Measure.map_apply curryField_meas MeasurableSet.univ]
    simpa using C.probability
  · intro z b
    obtain ⟨Y,hY,hae⟩:=h.tail_deterministic z.1 b
    refine ⟨Y∘sliceRead z.2,hY.comp (slice_tail_meas z.2),?_⟩
    have hYm:Measurable Y:=Measurable.of_comap_le (hY.comap_le.trans tailSigma_le_default)
    have hm:MeasurableSet {X:Observed|Y X=X z.1 b}:=measurableSet_eq_fun hYm (measurable_input_bit _ _)
    rw [←whole_marginal C z.2,ae_map_iff (sliceRead_meas z.2).aemeasurable hm] at hae
    exact hae
  · intro z
    have heq:=h.fair_marker z.1
    rw [←whole_marginal C z.2] at heq
    have hm:MeasurableSet {X:Observed|X z.1 0=1}:=measurable_input_bit z.1 0 (measurableSet_singleton 1)
    rw [Measure.map_apply (sliceRead_meas z.2) hm] at heq
    exact heq

/-- Full dimension range, expressed on the canonical additive lattice
Site × ℤ^k ≃ ℤ^(k+2), with explicit coordinate order above. -/
theorem burton_finite_state (facts:FairProductFacts) (skew:SkewProductFact)
    (rsw:RSWFact) (copy:CopiesFact) (k:ℕ) :
    ∃ν:Measure (Whole k),WholeAnswer k ν := by
  obtain ⟨μ,hμ⟩:=plane_answer facts skew rsw
  exact whole_answer_from_plane hμ copy

end Burton
