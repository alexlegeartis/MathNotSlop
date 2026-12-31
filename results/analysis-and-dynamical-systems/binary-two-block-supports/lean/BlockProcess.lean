import Process
import Mathlib.MeasureTheory.Measure.Count
open Set Function MeasureTheory
open scoped ENNReal BigOperators
namespace BinaryTwoBlock
variable {α : Type*} [MeasurableSpace α]

-- Full disjoint-coordinate independence, using sigma-algebra events determined by coordinates.
def DisjointIndependent (μ : Measure (Seq α)) : Prop :=
  ∀ (I J : Set ℤ) (A B : Set (Seq α)),Disjoint I J→MeasurableSet A→MeasurableSet B→
    Determined I A→Determined J B→μ (A∩B)=μ A*μ B

-- The ordinary iid product law, expressed by its finite marginals, permutation stationarity,
-- and independence of events on disjoint coordinate sets.
structure IidInput (ν : Measure α) (μ : Measure (Seq α)) : Prop where
  stationary : Stationary μ
  independent : DisjointIndependent μ
  finite_marginals : ∀ (I : Type) [Fintype I] (e : I ↪ ℤ),
    MeasurePreserving (fun x : Seq α=>x ∘ e) μ (iid ν I)

def blockOutput (G : Graph α) (x : Seq α) : Seq Bool := fun i=>G (x i) (x (i+1))

theorem measurable_blockOutput {G : Graph α} (hG : Measurable (fun z : α×α=>G z.1 z.2)) :
    Measurable (blockOutput G) := by
  apply measurable_pi_lambda
  intro i
  have hm : Measurable (fun x : Seq α=>(x i,x (i+1))) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply (i+1))
  exact hG.comp hm

theorem measurable_seqShift (k : ℤ) : Measurable (@seqShift α k) :=
  measurable_pi_lambda _ fun _=>measurable_pi_apply _

theorem block_stationary {ν : Measure α} {μ : Measure (Seq α)} (hi : IidInput ν μ)
    {G : Graph α} (hG : Measurable (fun z : α×α=>G z.1 z.2)) :
    Stationary (μ.map (blockOutput G)) := by
  intro k
  refine ⟨measurable_seqShift k,?_⟩
  have he : seqShift k ∘ blockOutput G=blockOutput G ∘ seqShift k := by
    funext x j
    simp [seqShift,blockOutput,show j+k+1=j+1+k by ring]
  rw [Measure.map_map (measurable_seqShift k) (measurable_blockOutput hG),he,
    ←Measure.map_map (measurable_blockOutput hG) (measurable_seqShift k),(hi.stationary k).map_eq]

theorem block_one_dependent {ν : Measure α} {μ : Measure (Seq α)} (hi : IidInput ν μ)
    {G : Graph α} (hG : Measurable (fun z : α×α=>G z.1 z.2)) :
    OneDependent (μ.map (blockOutput G)) := by
  intro i A B hA hB hpast hfuture
  have hm := measurable_blockOutput hG
  have hAp : Determined (Iic (i+1)) (blockOutput G ⁻¹' A) := by
    intro x y he
    apply hpast
    intro j hj
    change j ≤ i at hj
    change G (x j) (x (j+1))=G (y j) (y (j+1))
    rw [he j (by simp; omega),he (j+1) (by simp; omega)]
  have hBp : Determined (Ici (i+2)) (blockOutput G ⁻¹' B) := by
    intro x y he
    apply hfuture
    intro j hj
    change i+2 ≤ j at hj
    change G (x j) (x (j+1))=G (y j) (y (j+1))
    rw [he j hj,he (j+1) (by simp; omega)]
  have hdis : Disjoint (Iic (i+1)) (Ici (i+2)) := by
    rw [disjoint_left]
    intro x h1 h2
    change x ≤ i+1 at h1
    change i+2 ≤ x at h2
    omega
  rw [Measure.map_apply hm (hA.inter hB),Measure.map_apply hm hA,Measure.map_apply hm hB,preimage_inter]
  exact hi.independent _ _ _ _ hdis (hm hA) (hm hB) hAp hBp

theorem cylinder_indexed (w : Word) (k : ℤ) (x : Seq Bool) :
    x∈cylinder w k ↔ ∀ i : Fin w.length,x (k+i.val)=w.get i := by
  induction w generalizing k with
  | nil=>simp [cylinder]
  | cons b w ih=>
    constructor
    · rintro ⟨h0,h⟩ i
      refine Fin.cases ?_ (fun j=>?_) i
      · simpa using h0
      · have hh := (ih (k+1)).mp h j
        simpa [show ∀ j : ℕ, k+1+(j:ℤ)=k+(j+1:ℕ) by intro j; push_cast; ring] using hh
    · intro h
      refine ⟨?_,(ih _).mpr ?_⟩
      · simpa using h 0
      · intro j
        have hh := h j.succ
        simpa [show ∀ j : ℕ,k+1+(j:ℤ)=k+(j+1:ℕ) by intro j; push_cast; ring] using hh

def window (w : Word) (k : ℤ) : Fin (w.length+1) ↪ ℤ where
  toFun i := k+i.val
  inj' := by
    intro i j h
    apply Fin.ext
    dsimp at h
    exact_mod_cast (add_left_cancel h)

theorem block_cylinder_event (G : Graph α) (w : Word) (k : ℤ) :
    blockOutput G ⁻¹' cylinder w k = (fun x : Seq α=>x ∘ window w k) ⁻¹' wordEvent G w := by
  ext x
  rw [mem_preimage,cylinder_indexed]
  change (∀ i : Fin w.length,G (x (k+i.val)) (x (k+i.val+1))=w.get i) ↔ _
  change (∀ i : Fin w.length,G (x (k+i.val)) (x (k+i.val+1))=w.get i) ↔
    ∀ i : Fin w.length,G (x (window w k i.castSucc)) (x (window w k i.succ))=w.get i
  have he1 (i : Fin w.length) : window w k i.castSucc=k+i.val := rfl
  have he2 (i : Fin w.length) : window w k i.succ=k+i.val+1 := by
    change k+((i.val+1:ℕ):ℤ)=k+i.val+1
    push_cast
    ring
  simp only [he1,he2]

theorem block_cylinder_prob {ν : Measure α} {μ : Measure (Seq α)} [IsProbabilityMeasure ν]
    (hi : IidInput ν μ) {G : Graph α} (hG : Measurable (fun z : α×α=>G z.1 z.2))
    (w : Word) (k : ℤ) :
    (μ.map (blockOutput G)) (cylinder w k)=blockProb ν G w := by
  rw [Measure.map_apply (measurable_blockOutput hG) (cylinder_measurable _ _),block_cylinder_event]
  exact (hi.finite_marginals _ (window w k)).measure_preimage (measurable_wordEvent G hG _).nullMeasurableSet

theorem factor_classification {ν : Measure α} {μ : Measure (Seq α)} [IsProbabilityMeasure ν]
    (hi : IidInput ν μ) {G : Graph α} (hG : Measurable (fun z : α×α=>G z.1 z.2)) :
    (∀ w,0<(μ.map (blockOutput G)) (cylinder w 0)) ∨
    ∃ p,Pattern p ∧ AvoidLanguage (fun w=>0<(μ.map (blockOutput G)) (cylinder w 0)) p := by
  have he : (fun w=>0<(μ.map (blockOutput G)) (cylinder w 0))=BlockOccurs ν G := by
    funext w
    rw [block_cylinder_prob hi hG]
    rfl
  rcases arbitrary_support_classification ν finiteRamsey_proved G hG with hf|⟨p,hp,hL⟩
  · exact Or.inl (fun w=>by rw [block_cylinder_prob hi hG]; exact hf w)
  · exact Or.inr ⟨p,hp,by rw [he]; exact hL⟩

noncomputable def uniformFin (n : ℕ) : Measure (Fin n) :=
  (n : ℝ≥0∞)⁻¹ • Measure.count

instance uniformProb (n : ℕ) [NeZero n] : IsProbabilityMeasure (uniformFin n) := by
  constructor
  unfold uniformFin
  rw [Measure.smul_apply,Measure.count_univ,ENat.card_eq_coe_fintype_card,Fintype.card_fin]
  simp [ENNReal.inv_mul_cancel,NeZero.ne n]

theorem uniform_atom_pos (n : ℕ) [NeZero n] (i : Fin n) : 0<uniformFin n {i} := by
  rw [uniformFin,Measure.smul_apply,Measure.count_singleton,smul_eq_mul,mul_one]
  simp

theorem finite_graph_measurable {n : ℕ} (G : Graph (Fin n)) :
    Measurable (fun z : Fin n×Fin n=>G z.1 z.2) :=
  measurable_of_finite _

-- The usual countable iid product measure existence theorem for a finite input alphabet.
-- It is proved locally in HaarInput.lean by normalized Haar on the compact modular group.
-- This typed existence principle contains no support or dimension claim.
def FiniteIidExistence : Prop :=
  ∀ n : ℕ,∀ _ : NeZero n, ∃ μ : Measure (Seq (Fin n)),
    IsProbabilityMeasure μ ∧ IidInput (uniformFin n) μ

-- Produce an actual stationary 1-dependent process from any finite colored graph.
theorem finite_factor_exists (iidExists : FiniteIidExistence) {n : ℕ} (hn : 0<n)
    (G : Graph (Fin n)) :
    ∃ μ : Measure (Seq (Fin n)), ∃ _ : IsProbabilityMeasure μ,
      IidInput (uniformFin n) μ ∧ IsProbabilityMeasure (μ.map (blockOutput G)) ∧
      Stationary (μ.map (blockOutput G)) ∧ OneDependent (μ.map (blockOutput G)) ∧
      ∀ w, (0<(μ.map (blockOutput G)) (cylinder w 0)) ↔ Readable G w := by
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨μ,hμ,hi⟩ := iidExists n ‹NeZero n›
  letI := hμ
  have hm := finite_graph_measurable G
  refine ⟨μ,hμ,hi,Measure.isProbabilityMeasure_map (measurable_blockOutput hm).aemeasurable,
    block_stationary hi hm,block_one_dependent hi hm,?_⟩
  intro w
  rw [block_cylinder_prob hi hm]
  exact finite_occurrence_equiv (uniformFin n) (uniform_atom_pos n) G w

theorem pattern_process_exists (iidExists : FiniteIidExistence) {p : Word} (hp : Pattern p) :
    ∃ n : ℕ,∃ G : Graph (Fin n),∃ μ : Measure (Seq (Fin n)), ∃ _ : IsProbabilityMeasure μ,
      IidInput (uniformFin n) μ ∧ IsProbabilityMeasure (μ.map (blockOutput G)) ∧
      Stationary (μ.map (blockOutput G)) ∧ OneDependent (μ.map (blockOutput G)) ∧
      AvoidLanguage (fun w=>0<(μ.map (blockOutput G)) (cylinder w 0)) p := by
  obtain ⟨n,hn,G,hG⟩ := all_patterns_realizable hp
  obtain ⟨μ,hμ,hi,hp,hs,hd,hL⟩ := finite_factor_exists iidExists hn G
  exact ⟨n,G,μ,hμ,hi,hp,hs,hd,fun w=>(hL w).trans (hG w)⟩

theorem full_process_exists (iidExists : FiniteIidExistence) :
    ∃ G : Graph (Fin 2),∃ μ : Measure (Seq (Fin 2)), ∃ _ : IsProbabilityMeasure μ,
      IidInput (uniformFin 2) μ ∧ IsProbabilityMeasure (μ.map (blockOutput G)) ∧
      Stationary (μ.map (blockOutput G)) ∧ OneDependent (μ.map (blockOutput G)) ∧
      ∀ w,0<(μ.map (blockOutput G)) (cylinder w 0) := by
  let G : Graph (Fin 2) := fun x _=>decide (x=1)
  have hfull : Full G := by
    apply full_in (S:=univ) ⟨0,mem_univ _⟩
    intro y _ b
    cases b
    · exact ⟨0,mem_univ _,rfl⟩
    · exact ⟨1,mem_univ _,rfl⟩
  obtain ⟨μ,hμ,hi,hp,hs,hd,hL⟩ := finite_factor_exists iidExists (by omega : 0<2) G
  exact ⟨G,μ,hμ,hi,hp,hs,hd,fun w=>(hL w).mpr (hfull w)⟩

#print axioms factor_classification
#print axioms pattern_process_exists
end BinaryTwoBlock
