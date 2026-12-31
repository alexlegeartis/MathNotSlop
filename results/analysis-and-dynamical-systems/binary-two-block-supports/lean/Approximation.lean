import GridPos
open Set Function MeasureTheory Filter
open scoped BigOperators ENNReal
namespace BinaryTwoBlock
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

-- Fubini/currying for a finite collection of disjoint independent blocks.
theorem iid_sigma_curry {I : Type*} [Fintype I] (J : I→Type*) [∀ i,Fintype (J i)] :
    MeasurePreserving (MeasurableEquiv.piCurry (fun i (_ : J i)=>X))
      (iid μ (Σ i,J i)) (Measure.pi fun i=>iid μ (J i)) := by
  let e := MeasurableEquiv.piCurry (fun i (_ : J i)=>X)
  have he : MeasurePreserving e.symm (Measure.pi fun i=>iid μ (J i)) (iid μ (Σ i,J i)) := by
    refine ⟨e.symm.measurable,?_⟩
    apply Eq.symm
    unfold iid
    apply Measure.pi_eq
    intro s hs
    rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hs)]
    have he : e.symm ⁻¹' Set.pi univ s =
        Set.pi univ (fun i=>Set.pi univ (fun j=>s ⟨i,j⟩)) := by
      ext x
      simp only [mem_preimage,mem_univ_pi]
      exact ⟨fun h i j=>h ⟨i,j⟩,fun h ⟨i,j⟩=>h i j⟩
    rw [he,Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    exact (Fintype.prod_sigma (fun p : Σ i,J i=>μ (s p))).symm
  exact he.symm e.symm

def OccurringAtMost (G : Graph X) (L : ℕ) := {w : Word // w.length≤L ∧ BlockOccurs μ G w}
noncomputable instance (G : Graph X) (L : ℕ) : Fintype (OccurringAtMost μ G L) := by
  classical
  let f : OccurringAtMost μ G L→(Fin L→Option Bool) := fun w i=>w.val[i.val]?
  have h : Injective f := by
    intro u v huv
    apply Subtype.ext
    apply List.ext_getElem?'
    intro i hi
    have hi' : i<L := hi.trans_le (max_le u.property.1 v.property.1)
    exact congrFun huv ⟨i,hi'⟩
  letI : Finite (OccurringAtMost μ G L) := Finite.of_injective f h
  exact Fintype.ofFinite _
instance (G : Graph X) (L : ℕ) : Nonempty (OccurringAtMost μ G L) :=
  ⟨⟨[],by simp,empty_block_occurs μ G⟩⟩

def WitIndex (G : Graph X) (L : ℕ) := Σ w : OccurringAtMost μ G L,Fin (w.val.length+1)
noncomputable instance (G : Graph X) (L : ℕ) : Fintype (WitIndex μ G L) := by
  unfold WitIndex; infer_instance
instance (G : Graph X) (L : ℕ) : Nonempty (WitIndex μ G L) :=
  ⟨⟨⟨[],by simp,empty_block_occurs μ G⟩,0⟩⟩

theorem witness_positive (G : Graph X) (hG : Measurable (fun z : X×X=>G z.1 z.2)) (L : ℕ) :
    0 < iid μ (WitIndex μ G L) {x | ∀ w : OccurringAtMost μ G L,TupleOK G w.val (fun i=>x ⟨w,i⟩)} := by
  classical
  let I := OccurringAtMost μ G L
  let J := fun w : I=>Fin (w.val.length+1)
  have hm := iid_sigma_curry μ J
  let E := Set.pi univ (fun w : I=>wordEvent G w.val)
  have hE : MeasurableSet E := MeasurableSet.univ_pi fun _=>measurable_wordEvent G hG _
  have he : (MeasurableEquiv.piCurry (fun i (_ : J i)=>X)) ⁻¹' E =
      {x : WitIndex μ G L→X | ∀ w : I,TupleOK G w.val (fun i=>x ⟨w,i⟩)} := by
    ext x
    simp [E,wordEvent,MeasurableEquiv.coe_piCurry,Sigma.curry]
    rfl
  change 0 < iid μ (Σ i,J i) {x | ∀ w : I,TupleOK G w.val (fun i=>x ⟨w,i⟩)}
  change _ = {x : (Σ i,J i)→X | ∀ w : I,TupleOK G w.val (fun i=>x ⟨w,i⟩)} at he
  rw [←he,hm.measure_preimage hE.nullMeasurableSet]
  unfold E
  rw [Measure.pi_pi]
  exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun w _=>ne_of_gt w.property.2)

-- We partition the witness event by finitely many directed color assignments.
def colorEvent {I : Type*} (G : Graph X) (C : Graph I) : Set (I→X) :=
  {x | ∀ i j,i≠j→G (x i) (x j)=C i j}
theorem color_measurable {I : Type*} [Fintype I] (G : Graph X)
    (hG : Measurable (fun z : X×X=>G z.1 z.2)) (C : Graph I) :
    MeasurableSet (colorEvent G C) := by
  classical
  have he : colorEvent G C = ⋂ i : I,⋂ j : I,⋂ _ : i≠j, {x | G (x i) (x j)=C i j} := by ext x; simp [colorEvent]
  rw [he]
  refine MeasurableSet.iInter fun i=>MeasurableSet.iInter fun j=>MeasurableSet.iInter fun _=>?_
  have h : Measurable (fun x : I→X=>(x i,x j)) := (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  exact (hG.comp h) (measurableSet_singleton _)

theorem positive_color_partition {I : Type*} [Fintype I] (G : Graph X)
    {E : Set (I→X)} (hE : 0 < iid μ I E) :
    ∃ C : Graph I,0 < iid μ I (E ∩ colorEvent G C) := by
  classical
  have he : E = ⋃ C : Graph I,E ∩ colorEvent G C := by
    ext x
    simp only [mem_iUnion,mem_inter_iff]
    exact ⟨fun hx=>⟨fun i j=>G (x i) (x j),hx,fun _ _ _=>rfl⟩,fun ⟨_,hx,_⟩=>hx⟩
  rw [he] at hE
  exact exists_measure_pos_of_not_measure_iUnion_null (ne_of_gt hE)

-- Exact classical finite two-color Ramsey theorem, in directed-forward formulation.
-- The exact principle is proved locally in RamseyChecked.lean and discharged in Main.lean.
def FiniteRamsey : Prop :=
  ∀ k : ℕ, ∃ R : ℕ, 0<R ∧ ∀ c : Fin R→Fin R→Bool,
    ∃ (s : Fin k ↪o Fin R) (b : Bool),∀ i j,i<j→c (s i) (s j)=b

theorem iid_all_forbidden_ae {J : Type*} [Fintype J] (G : Graph X)
    (hG : Measurable (fun z : X×X=>G z.1 z.2)) :
    ∀ᵐ x ∂iid μ J,∀ w : Word,¬BlockOccurs μ G w→∀ e : Fin (w.length+1) ↪ J,
        ¬TupleOK G w (x ∘ e) := by
  classical
  apply ae_all_iff.mpr
  intro w
  by_cases hw : BlockOccurs μ G w
  · exact Filter.Eventually.of_forall fun _ h=>False.elim (h hw)
  · have hh : ∀ᵐ x ∂iid μ J,∀ e : Fin (w.length+1) ↪ J,¬TupleOK G w (x ∘ e) :=
      ae_all_iff.mpr fun e=>iid_forbidden_embedding_ae μ G hG hw e
    filter_upwards [hh] with x hx using fun _=>hx

-- The finite approximation is valid for arbitrary measurable input spaces, including atoms.
theorem finite_approximation (ramsey : FiniteRamsey) (G : Graph X)
    (hG : Measurable (fun z : X×X=>G z.1 z.2)) (L : ℕ) :
    ∃ n : ℕ,0<n ∧ ∃ C : Graph (Fin n),∀ w : Word,w.length≤L→
        (BlockOccurs μ G w ↔ Readable C w) := by
  classical
  let I := WitIndex μ G L
  let n := Fintype.card I
  let e : I≃Fin n := Fintype.equivFin I
  have hn : 0<n := Fintype.card_pos
  let E₀ : Set (I→X) := {x | ∀ w : OccurringAtMost μ G L,TupleOK G w.val (fun i=>x ⟨w,i⟩)}
  have hE₀ : MeasurableSet E₀ := by
    have he : E₀ = ⋂ w : OccurringAtMost μ G L,
        (fun x : I→X=>fun i : Fin (w.val.length+1)=>x ⟨w,i⟩) ⁻¹' wordEvent G w.val := by ext x; simp [E₀,wordEvent]
    rw [he]
    exact MeasurableSet.iInter fun w=>(measurable_pi_lambda _ fun _=>measurable_pi_apply _) (measurable_wordEvent G hG _)
  let E : Set (Fin n→X) := (fun x=>x ∘ e) ⁻¹' E₀
  have hE : 0 < iid μ (Fin n) E := by
    change 0 < iid μ (Fin n) ((fun x=>x ∘ e.toEmbedding) ⁻¹' E₀)
    rw [(iid_projection μ e.toEmbedding).measure_preimage hE₀.nullMeasurableSet]
    exact witness_positive μ G hG L
  obtain ⟨C,hC⟩ := positive_color_partition μ G hE
  have hCp : 0 < iid μ (Fin n) (colorEvent G C) :=
    hC.trans_le (measure_mono inter_subset_right)
  have hne : (E ∩ colorEvent G C).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h,measure_empty] at hC
    exact lt_irrefl _ hC
  obtain ⟨x₀,hxE,hxC⟩ := hne
  obtain ⟨R,hR,hramsey⟩ := ramsey (L+1)
  have hgrid := grid_positive μ R n (color_measurable G hG C) hCp
  let J := fun _ : Fin n=>Fin R
  let Z := Σ i : Fin n,J i
  let cury := MeasurableEquiv.piCurry (fun i (_ : J i)=>X)
  let T : Set (Z→X) := cury ⁻¹' gridEvent n R (colorEvent G C)
  have hT : 0 < iid μ Z T := by
    change 0 < iid μ Z (cury ⁻¹' gridEvent n R (colorEvent G C))
    rw [(iid_sigma_curry μ J).measure_preimage (grid_measurable n R (color_measurable G hG C)).nullMeasurableSet]
    exact hgrid
  have hAE := iid_all_forbidden_ae μ G hG (J:=Z)
  obtain ⟨z,hzT,hzA⟩ : ∃ z : Z→X,z∈T ∧ ∀ w : Word,¬BlockOccurs μ G w→
      ∀ p : Fin (w.length+1) ↪ Z,¬TupleOK G w (z ∘ p) := by
    by_contra! h
    have hnull := ae_iff.mp hAE
    have hsub : T ⊆ {x : Z→X | ¬∀ w : Word,¬BlockOccurs μ G w→∀ p : Fin (w.length+1) ↪ Z,¬TupleOK G w (x ∘ p)} := by
      intro x hx hh
      obtain ⟨w,hw,p,hp⟩ := h x hx
      exact hh w hw p hp
    have hz : iid μ Z T=0 := measure_mono_null hsub hnull
    rw [hz] at hT
    exact lt_irrefl _ hT
  have hcross (i j : Fin n) (hij : i≠j) (a b : Fin R) : G (z ⟨i,a⟩) (z ⟨j,b⟩)=C i j := by
    let sel : Fin n→Fin R := fun k=>if k=i then a else b
    have hh := hzT sel i j hij
    change G (z ⟨i,sel i⟩) (z ⟨j,sel j⟩)=C i j at hh
    simpa [sel,hij,Ne.symm hij] using hh
  choose s b hs using fun i : Fin n=>hramsey (fun a d=>G (z ⟨i,a⟩) (z ⟨i,d⟩))
  let C' : Graph (Fin n) := fun i j=>if i=j then b i else C i j
  refine ⟨n,hn,C',?_⟩
  intro w hw
  constructor
  · intro h
    let v : OccurringAtMost μ G L := ⟨w,hw,h⟩
    let p : Fin (w.length+1)→Fin n := fun i=>e ⟨v,i⟩
    have pinj : Injective p := fun i j he=>by
      have hh := e.injective he
      exact eq_of_heq (Sigma.mk.inj_iff.mp hh).2
    have hww := hxE v
    refine (readable_tuple _ _).mpr ⟨p,?_⟩
    intro i
    have hn' : p i.castSucc≠p i.succ := fun he=>by have hh:=congrArg Fin.val (pinj he); simp at hh
    have hc := hxC (p i.castSucc) (p i.succ) hn'
    change C' (p i.castSucc) (p i.succ)=w.get i
    rw [show C' (p i.castSucc) (p i.succ)=C (p i.castSucc) (p i.succ) from if_neg hn',←hc]
    exact hww i
  · intro hread
    by_contra hforb
    obtain ⟨p,hp⟩ := (readable_tuple _ _).mp hread
    let k : Fin (w.length+1)→Fin (L+1) := fun t=>⟨t.val,by have := t.isLt; omega⟩
    let j : Fin (w.length+1)→Z := fun t=>⟨p t,s (p t) (k t)⟩
    have hj : Injective j := by
      intro i l he
      have hpar : p i=p l := congrArg Sigma.fst he
      have he' : s (p i) (k i)=s (p l) (k l) := by
        have h := congrArg (fun x : Z=>x.2) he
        exact h
      rw [←hpar] at he'
      apply Fin.ext
      exact congrArg (fun t : Fin (L+1)=>t.val) ((s (p i)).injective he')
    let je : Fin (w.length+1) ↪ Z := ⟨j,hj⟩
    apply hzA w hforb je
    intro i
    let u := p i.castSucc
    let v := p i.succ
    have hcol := hp i
    change C' u v=w.get i at hcol
    change G (z ⟨u,s u (k i.castSucc)⟩) (z ⟨v,s v (k i.succ)⟩)=w.get i
    by_cases he : u=v
    · have hlt : k i.castSucc<k i.succ := by change i.val < i.val+1; omega
      have hh := hs u (k i.castSucc) (k i.succ) hlt
      rw [←he]
      rw [hh]
      simpa [C',←he] using hcol
    · rw [hcross u v he]
      simpa [C',he] using hcol

theorem arbitrary_support_classification (ramsey : FiniteRamsey) (G : Graph X)
    (hG : Measurable (fun z : X×X=>G z.1 z.2)) :
    (∀ w,BlockOccurs μ G w) ∨ ∃ p,Pattern p ∧ AvoidLanguage (BlockOccurs μ G) p := by
  classical
  by_cases hfull : ∀ w,BlockOccurs μ G w
  · exact Or.inl hfull
  · right
    obtain ⟨v,hv⟩ := not_forall.mp hfull
    let h : ∃ n : ℕ,∃ v : Word,v.length=n ∧ ¬BlockOccurs μ G v := ⟨v.length,v,rfl,hv⟩
    obtain ⟨w,hlen,hw⟩ := Nat.find_spec h
    have hshort : ShortestMissing (BlockOccurs μ G) w := by
      refine ⟨hw,fun v hv=>?_⟩
      by_contra he
      exact Nat.find_min h (show v.length<Nat.find h by omega) ⟨v,rfl,he⟩
    have hgraph (L : ℕ) (hL : w.length≤L) :
        ∃ n : ℕ,0<n ∧ ∃ C : Graph (Fin n),Pattern w ∧ AvoidLanguage (Readable C) w ∧
          ∀ v : Word,v.length≤L→(BlockOccurs μ G v ↔ Readable C v) := by
      obtain ⟨n,hn,C,hC⟩ := finite_approximation μ ramsey G hG L
      letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
      have hsh : ShortestMissing (Readable C) w := by
        refine ⟨fun hr=>hw ((hC w hL).mpr hr),fun v hv=>(hC v (hv.le.trans hL)).mp (hshort.2 v hv)⟩
      obtain ⟨hp,havoid⟩ := finite_shortest_classification hsh
      exact ⟨n,hn,C,hp,havoid,hC⟩
    obtain ⟨n,hn,C,hp,_,_⟩ := hgraph w.length le_rfl
    refine ⟨w,hp,?_⟩
    intro v
    obtain ⟨n,hn,C,_,havoid,hC⟩ := hgraph (max w.length v.length) (le_max_left _ _)
    exact (hC v (le_max_right _ _)).trans (havoid v)

#print axioms arbitrary_support_classification
end BinaryTwoBlock
