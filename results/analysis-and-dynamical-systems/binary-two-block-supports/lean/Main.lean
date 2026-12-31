import ExactStatements
import HaarInput
open Set Function MeasureTheory
open scoped ENNReal BigOperators
namespace BinaryTwoBlock

theorem pattern_nonempty {p : Word} (hp : Pattern p) : p≠[] := by
  obtain ⟨a,ha,h|h|h|h|h|h⟩ := hp <;> subst p
  all_goals intro he
  all_goals have hl := congrArg List.length he
  all_goals simp only [run_length,mixed_length,alt_length,swap_length,List.length_nil] at hl
  all_goals omega

theorem avoid_pattern_unique {P : Word→Prop} {p q : Word}
    (hp : AvoidLanguage P p) (hq : AvoidLanguage P q) : p=q := by
  have hc : Contains p q := by
    by_contra hn
    exact (hp p).mp ((hq p).mpr hn) (contains_refl _)
  have hc' : Contains q p := by
    by_contra hn
    exact (hq q).mp ((hp q).mpr hn) (contains_refl _)
  exact (contains_eq_of_length hc (le_antisymm (contains_length hc) (contains_length hc'))).symm

-- Lemma 2, actual word probabilities of arbitrary measurable binary two-block factors.
theorem exact_finite_approximation {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] (G : Graph X) (hG : Measurable (fun z : X×X=>G z.1 z.2)) (L : ℕ) :
    ∃ n : ℕ,0<n ∧ ∃ C : Graph (Fin n),∀ w : Word,w.length≤L→
      (BlockOccurs ν G w ↔ Readable C w) :=
  finite_approximation ν finiteRamsey_proved G hG L

-- Theorem 1: complete support classification including uniqueness and the empty word.
theorem exact_two_block_support {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] (G : Graph X) (hG : Measurable (fun z : X×X=>G z.1 z.2)) :
    (∀ w,BlockOccurs ν G w) ∨ ∃! p, p≠[] ∧ Pattern p ∧ AvoidLanguage (BlockOccurs ν G) p := by
  rcases arbitrary_support_classification ν finiteRamsey_proved G hG with h|⟨p,hp,hL⟩
  · exact Or.inl h
  · exact Or.inr ⟨p,⟨pattern_nonempty hp,hp,hL⟩,fun q hq=>avoid_pattern_unique hq.2.2 hL⟩

-- The real output law for an arbitrary bi-infinite input measure with iid finite marginals.
-- No extra stationarity or independence hypothesis is needed to classify its finite support.
theorem exact_actual_iid_factor_support {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] (μ : Measure (Seq X))
    (hmarg : ∀ n : ℕ,∀ e : Fin n ↪ ℤ, MeasurePreserving
      (fun x : Seq X=>x ∘ e) μ (iid ν (Fin n)))
    (G : Graph X) (hG : Measurable (fun z : X×X=>G z.1 z.2)) :
    (∀ w,0<(μ.map (blockOutput G)) (cylinder w 0)) ∨
    ∃! p,p≠[] ∧ Pattern p ∧ AvoidLanguage (fun w=>0<(μ.map (blockOutput G)) (cylinder w 0)) p := by
  have hp (w : Word) : (μ.map (blockOutput G)) (cylinder w 0)=blockProb ν G w := by
    rw [Measure.map_apply (measurable_blockOutput hG) (cylinder_measurable _ _),block_cylinder_event]
    exact (hmarg _ (window w 0)).measure_preimage (measurable_wordEvent G hG w).nullMeasurableSet
  have he : (fun w=>0<(μ.map (blockOutput G)) (cylinder w 0))=BlockOccurs ν G := by
    funext w
    rw [hp]
    rfl
  rcases exact_two_block_support ν G hG with hf|hh
  · exact Or.inl (fun w=>by rw [hp]; exact hf w)
  · exact Or.inr (by rw [he]; exact hh)

-- Every listed language is actually realized by a stationary 1-dependent factor of
-- independent uniform finite-alphabet inputs, not merely by an abstract colored graph.
theorem all_listed_languages (p : Word) (hp : Pattern p) :
    ∃ n : ℕ,0<n ∧ ∃ G : Graph (Fin n),∃ μ : Measure (Seq (Fin n)), ∃ _ : IsProbabilityMeasure μ,
      IsProbabilityMeasure (uniformFin n) ∧ IidInput (uniformFin n) μ ∧
      IsProbabilityMeasure (μ.map (blockOutput G)) ∧
      Stationary (μ.map (blockOutput G)) ∧ OneDependent (μ.map (blockOutput G)) ∧
      AvoidLanguage (fun w=>0<(μ.map (blockOutput G)) (cylinder w 0)) p := by
  obtain ⟨n,hn,G,hG⟩ := all_patterns_realizable hp
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  obtain ⟨μ,hμ,hi,hp,hs,hd,hL⟩ := finite_factor_exists finiteIidExistence_proved hn G
  exact ⟨n,hn,G,μ,hμ,uniformProb n,hi,hp,hs,hd,fun w=>(hL w).trans (hG w)⟩

def fairBitGraph : Graph (Fin 2) := fun x _=>decide (x=1)

theorem full_language_realized :
    ∃ μ : Measure (Seq (Fin 2)), ∃ _ : IsProbabilityMeasure μ,
      IidInput (uniformFin 2) μ ∧ IsProbabilityMeasure (μ.map (blockOutput fairBitGraph)) ∧
      Stationary (μ.map (blockOutput fairBitGraph)) ∧ OneDependent (μ.map (blockOutput fairBitGraph)) ∧
      ∀ w,0<(μ.map (blockOutput fairBitGraph)) (cylinder w 0) := by
  have hfull : Full fairBitGraph := by
    apply full_in (S:=univ) ⟨0,mem_univ _⟩
    intro y _ b
    cases b
    · exact ⟨0,mem_univ _,rfl⟩
    · exact ⟨1,mem_univ _,rfl⟩
  obtain ⟨μ,hμ,hi,hp,hs,hd,hL⟩ := finite_factor_exists finiteIidExistence_proved (by omega : 0<2) fairBitGraph
  exact ⟨μ,hμ,hi,hp,hs,hd,fun w=>(hL w).mpr (hfull w)⟩

-- Both specified three-input counterexamples, exactly as stated in §1 of the note.
theorem exact_two_counterexamples :
    ∃ μ₁ μ₂ : Measure (Seq (Fin 3)), ∃ _ : IsProbabilityMeasure μ₁,∃ _ : IsProbabilityMeasure μ₂,
      IidInput (uniformFin 3) μ₁ ∧ IidInput (uniformFin 3) μ₂ ∧
      IsProbabilityMeasure (μ₁.map (blockOutput exampleOne)) ∧
      IsProbabilityMeasure (μ₂.map (blockOutput exampleTwo)) ∧
      Stationary (μ₁.map (blockOutput exampleOne)) ∧ OneDependent (μ₁.map (blockOutput exampleOne)) ∧
      Stationary (μ₂.map (blockOutput exampleTwo)) ∧ OneDependent (μ₂.map (blockOutput exampleTwo)) ∧
      ProcessMissing (μ₁.map (blockOutput exampleOne)) (alt 2) ∧
      ProcessMissing (μ₂.map (blockOutput exampleTwo)) (mixed 2) ∧
      ¬DeValkAllowed (alt 2) ∧ ¬DeValkAllowed (mixed 2) :=
  explicit_counterexamples finiteIidExistence_proved

-- Literal negation of the source's conjecture about ALL binary stationary 1-dependent processes.
theorem deValk_original_false :
    ¬∀ (μ : Measure (Seq Bool)), IsProbabilityMeasure μ→Stationary μ→OneDependent μ→
      ∀ p : Word,ProcessMissing μ p→DeValkAllowed p := by
  intro h
  obtain ⟨μ₁,μ₂,_,_,_,_,hp₁,_,hs₁,hd₁,_,_,hmiss,_,hn,_⟩ := exact_two_counterexamples
  exact hn (h _ hp₁ hs₁ hd₁ (alt 2) hmiss)

-- Theorem 4: exact minimal dimension (existence and lower bound) for ALL stationary
-- one-dependent processes, not just block factors, including complementary colors.
theorem all_process_min_dimension (μ : Measure (Seq Bool)) [IsProbabilityMeasure μ]
    (hs : Stationary μ) (hd : OneDependent μ) {a : ℕ} (ha : 0<a) :
    ((ProcessMissing μ (run a) ∨ ProcessMissing μ (swap (run a))) →
      MatrixMinDim (processLaw μ hs hd) a) ∧
    ((ProcessMissing μ (mixed a) ∨ ProcessMissing μ (swap (mixed a))) →
      MatrixMinDim (processLaw μ hs hd) (a+1)) ∧
    ((ProcessMissing μ (alt a) ∨ ProcessMissing μ (swap (alt a))) →
      MatrixMinDim (processLaw μ hs hd) (a+1)) :=
  exact_source_dimension μ hs hd ha

#check exact_finite_approximation
#check exact_two_block_support
#check exact_actual_iid_factor_support
#check all_listed_languages
#check full_language_realized
#check exact_two_counterexamples
#check deValk_original_false
#check all_process_min_dimension
#check mixed_alt_overlap
#check empty_word_always

#print axioms finiteRamsey_proved
#print axioms grid_positive
#print axioms finite_classification
#print axioms exact_finite_approximation
#print axioms exact_two_block_support
#print axioms exact_actual_iid_factor_support
#print axioms finiteIidExistence_proved
#print axioms all_listed_languages
#print axioms full_language_realized
#print axioms exact_two_counterexamples
#print axioms deValk_original_false
#print axioms all_process_min_dimension
#print axioms mixed_alt_overlap
#print axioms empty_word_always
end BinaryTwoBlock
