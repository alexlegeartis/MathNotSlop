import Core
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Dirac

open BigOperators MeasureTheory Set Filter
namespace JuilletDiamond
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable {I : Type} [Fintype I]

/-- An arbitrary real random variable whose law is supported on a prescribed
finite list of distinct real values. The finite support is only a.e.; the
underlying probability space is unrestricted. -/
structure AtomPartition (I : Type) (μ : Measure Ω) (v : I → ℝ) where
  X : Ω → ℝ
  measurable_X : Measurable X
  inj_v : Function.Injective v
  supported : ∀ᵐ ω ∂μ, ∃ i, X ω = v i

variable {μ}
def AtomPartition.atom {v : I → ℝ} (P : AtomPartition I μ v) (i : I) : Set Ω :=
  {ω | P.X ω = v i}

theorem AtomPartition.measurable_atom {v : I → ℝ}
    (P : AtomPartition I μ v) (i : I) : MeasurableSet (P.atom i) :=
  (measurableSet_singleton (v i)).preimage P.measurable_X

theorem AtomPartition.disjoint_atoms {v : I → ℝ} (P : AtomPartition I μ v) :
    Pairwise (fun i j => Disjoint (P.atom i) (P.atom j)) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro ω hi hj
  exact hij (P.inj_v ((show P.X ω = v i from hi).symm.trans (show P.X ω = v j from hj)))

theorem AtomPartition.sum_inter {v : I → ℝ} [IsFiniteMeasure μ]
    (P : AtomPartition I μ v) {E : Set Ω} (hE : MeasurableSet E) :
    (∑ i, μ.real (E ∩ P.atom i)) = μ.real E := by
  classical
  let f : I → Set Ω := fun i => E ∩ P.atom i
  have hd : Pairwise (fun i j => Disjoint (f i) (f j)) := by
    intro i j hij
    exact (P.disjoint_atoms hij).mono (inter_subset_right) (inter_subset_right)
  have hme : ∀ i, MeasurableSet (f i) := fun i => hE.inter (P.measurable_atom i)
  change (∑ i, μ.real (f i)) = μ.real E
  rw [← measureReal_iUnion_fintype hd hme]
  apply measureReal_congr
  filter_upwards [P.supported] with ω hw
  change (ω ∈ ⋃ i, f i) = (ω ∈ E)
  simp only [mem_iUnion, f, mem_inter_iff, AtomPartition.atom, mem_setOf_eq]
  exact propext ⟨fun ⟨_, he, _⟩ => he, fun he => let ⟨i, hi⟩ := hw; ⟨i, he, hi⟩⟩

variable {O A B Z : Type} [Fintype O] [Fintype A] [Fintype B] [Fintype Z]
variable {vo : O → ℝ} {va : A → ℝ} {vb : B → ℝ} {vz : Z → ℝ}
variable (P : AtomPartition O μ vo) (Q : AtomPartition A μ va)
    (R : AtomPartition B μ vb) (S : AtomPartition Z μ vz)

/-- The joint law of four measurable real random variables with finite
supports. This is the pushforward mass of each possible tuple. -/
def jointTable : Table O A B Z :=
  fun o a b z => μ.real (P.atom o ∩ Q.atom a ∩ R.atom b ∩ S.atom z)

theorem joint_nonneg : Nonnegative (jointTable P Q R S) :=
  fun _ _ _ _ => measureReal_nonneg

variable [IsFiniteMeasure μ]
theorem joint_oaz (o : O) (a : A) (z : Z) :
    oaz (jointTable P Q R S) o a z = μ.real (P.atom o ∩ Q.atom a ∩ S.atom z) := by
  unfold oaz jointTable
  simpa only [inter_assoc, inter_left_comm, inter_comm] using
    R.sum_inter ((P.measurable_atom o).inter (Q.measurable_atom a) |>.inter (S.measurable_atom z))

theorem joint_obz (o : O) (b : B) (z : Z) :
    obz (jointTable P Q R S) o b z = μ.real (P.atom o ∩ R.atom b ∩ S.atom z) := by
  unfold obz jointTable
  simpa only [inter_assoc, inter_left_comm, inter_comm] using
    Q.sum_inter ((P.measurable_atom o).inter (R.measurable_atom b) |>.inter (S.measurable_atom z))

theorem joint_oa (o : O) (a : A) :
    oa (jointTable P Q R S) o a = μ.real (P.atom o ∩ Q.atom a) := by
  rw [oa_sum_oaz]
  simp_rw [joint_oaz]
  exact S.sum_inter ((P.measurable_atom o).inter (Q.measurable_atom a))

theorem joint_ob (o : O) (b : B) :
    ob (jointTable P Q R S) o b = μ.real (P.atom o ∩ R.atom b) := by
  rw [ob_sum_obz]
  simp_rw [joint_obz]
  exact S.sum_inter ((P.measurable_atom o).inter (R.measurable_atom b))

theorem joint_az (a : A) (z : Z) :
    az (jointTable P Q R S) a z = μ.real (Q.atom a ∩ S.atom z) := by
  rw [az_sum_oaz]
  simp_rw [joint_oaz]
  simpa only [inter_assoc, inter_left_comm, inter_comm] using
    P.sum_inter ((Q.measurable_atom a).inter (S.measurable_atom z))

theorem joint_bz (b : B) (z : Z) :
    bz (jointTable P Q R S) b z = μ.real (R.atom b ∩ S.atom z) := by
  change (∑ o, obz (jointTable P Q R S) o b z) = _
  simp_rw [joint_obz]
  simpa only [inter_assoc, inter_left_comm, inter_comm] using
    P.sum_inter ((R.measurable_atom b).inter (S.measurable_atom z))

theorem joint_margO (o : O) :
    margO (jointTable P Q R S) o = μ.real (P.atom o) := by
  rw [margO_sum_oa]
  simp_rw [joint_oa]
  exact Q.sum_inter (P.measurable_atom o)

theorem joint_margA (a : A) :
    margA (jointTable P Q R S) a = μ.real (Q.atom a) := by
  rw [margA_sum_oa]
  simp_rw [joint_oa]
  simpa only [inter_comm] using P.sum_inter (Q.measurable_atom a)

theorem joint_margB (b : B) :
    margB (jointTable P Q R S) b = μ.real (R.atom b) := by
  rw [margB_sum_ob]
  simp_rw [joint_ob]
  simpa only [inter_comm] using P.sum_inter (R.measurable_atom b)

theorem joint_margZ (z : Z) :
    margZ (jointTable P Q R S) z = μ.real (S.atom z) := by
  rw [margZ_sum_az]
  simp_rw [joint_az]
  simpa only [inter_comm] using Q.sum_inter (S.measurable_atom z)

/-- The necessary Markov condition on a three-element chain of times:
the origin and endpoint are conditionally independent given the middle.
For finite support, this is precisely the following identity of event
probabilities (including the vacuous zero-mass fibers). -/
def ChainMarkov {J : Type} {w : J → ℝ}
    (Middle : AtomPartition J μ w) : Prop :=
  ∀ o j z, μ.real (P.atom o ∩ Middle.atom j ∩ S.atom z) *
    μ.real (Middle.atom j) =
    μ.real (P.atom o ∩ Middle.atom j) * μ.real (Middle.atom j ∩ S.atom z)

theorem joint_markovA (h : ChainMarkov P S Q) :
    MarkovA (jointTable P Q R S) := by
  intro o a z
  rw [joint_oaz, joint_margA, joint_oa, joint_az]
  exact h o a z

theorem joint_markovB (h : ChainMarkov P S R) :
    MarkovB (jointTable P Q R S) := by
  intro o b z
  rw [joint_obz, joint_margB, joint_ob, joint_bz]
  exact h o b z

/-- Almost-sure increasing paths on the four comparable covering pairs. -/
def AEIncreasing : Prop :=
  ∀ᵐ ω ∂μ, P.X ω ≤ Q.X ω ∧ P.X ω ≤ R.X ω ∧
    Q.X ω ≤ S.X ω ∧ R.X ω ≤ S.X ω

theorem joint_increasing (h : AEIncreasing P Q R S) :
    Increasing (jointTable P Q R S) vo va vb vz := by
  intro o a b z hp
  by_contra hn
  have hnull : (P.atom o ∩ Q.atom a ∩ R.atom b ∩ S.atom z : Set Ω) =ᵐ[μ] (∅ : Set Ω) := by
    filter_upwards [h] with ω hω
    change (ω ∈ P.atom o ∩ Q.atom a ∩ R.atom b ∩ S.atom z) = (ω ∈ (∅ : Set Ω))
    simp only [mem_inter_iff, AtomPartition.atom, mem_setOf_eq, mem_empty_iff_false]
    apply propext
    constructor
    · rintro ⟨⟨⟨ho, ha⟩, hb⟩, hz⟩
      exact hn (by rw [ho, ha, hb, hz] at hω; exact hω)
    · exact False.elim
  have hzero := measureReal_congr hnull
  simp only [measureReal_empty] at hzero
  unfold jointTable at hp
  linarith

/-- Integration of a finite-supported random variable over any event:
all terms of the finite sum arise from the actual restricted measure. -/
theorem AtomPartition.integral_sub_const {v : I → ℝ} (T : AtomPartition I μ v)
    (E : Set Ω) (c : ℝ) :
    (∫ ω in E, (T.X ω - c) ∂μ) =
      ∑ i, (v i - c) * μ.real (E ∩ T.atom i) := by
  classical
  have heq : (fun ω => T.X ω - c) =ᵐ[μ.restrict E]
      (fun ω => ∑ i, (T.atom i).indicator (fun _ => v i - c) ω) := by
    filter_upwards [ae_restrict_of_ae T.supported (s := E)] with ω hw
    obtain ⟨i, hi⟩ := hw
    rw [Finset.sum_eq_single i]
    · have hmem : ω ∈ T.atom i := hi
      rw [indicator_of_mem hmem, hi]
    · intro j _ hj
      have hnot : ω ∉ T.atom j := by
        intro hmem
        exact hj (T.inj_v ((show T.X ω = v j from hmem).symm.trans hi))
      simp [indicator_apply, hnot]
    · simp
  rw [integral_congr_ae heq]
  rw [integral_finset_sum Finset.univ
    (fun i _ => (integrable_const (v i - c)).indicator (T.measurable_atom i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_indicator_const _ (T.measurable_atom i),
    measureReal_restrict_apply (T.measurable_atom i), smul_eq_mul, inter_comm (T.atom i)]
  exact mul_comm _ _

/-- The martingale identities on each atom of the natural past filtration.
They are exactly the elementary conditional expectation test when the
past takes finitely many values; no Markov assumption occurs here. -/
def AtomMartingale : Prop :=
  (∀ o, (∫ ω in P.atom o, Q.X ω - vo o ∂μ) = 0) ∧
  (∀ o, (∫ ω in P.atom o, R.X ω - vo o ∂μ) = 0) ∧
  (∀ o a, (∫ ω in P.atom o ∩ Q.atom a, S.X ω - va a ∂μ) = 0) ∧
  (∀ o b, (∫ ω in P.atom o ∩ R.atom b, S.X ω - vb b ∂μ) = 0)

theorem joint_martingale (h : AtomMartingale P Q R S) :
    Martingale (jointTable P Q R S) vo va vb vz := by
  rcases h with ⟨h1,h2,h3,h4⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro o
    have h := h1 o
    rw [Q.integral_sub_const] at h
    simpa only [joint_oa] using h
  · intro o
    have h := h2 o
    rw [R.integral_sub_const] at h
    simpa only [joint_ob] using h
  · intro o a
    have h := h3 o a
    rw [S.integral_sub_const] at h
    simpa only [joint_oaz] using h
  · intro o b
    have h := h4 o b
    rw [S.integral_sub_const] at h
    simpa only [joint_obz] using h

/-- Standard martingale identities in the integrated form, with tests
over every Borel event in the natural past (the single origin coordinate,
or the origin and the middle coordinate). This uses the actual real
random variables, not a finitely supported auxiliary process. -/
def NaturalMartingale : Prop :=
  (∀ E : Set ℝ, MeasurableSet E →
     (∫ ω in P.X ⁻¹' E, Q.X ω - P.X ω ∂μ) = 0) ∧
  (∀ E : Set ℝ, MeasurableSet E →
     (∫ ω in P.X ⁻¹' E, R.X ω - P.X ω ∂μ) = 0) ∧
  (∀ E : Set (ℝ × ℝ), MeasurableSet E →
     (∫ ω in (fun ω => (P.X ω, Q.X ω)) ⁻¹' E, S.X ω - Q.X ω ∂μ) = 0) ∧
  (∀ E : Set (ℝ × ℝ), MeasurableSet E →
     (∫ ω in (fun ω => (P.X ω, R.X ω)) ⁻¹' E, S.X ω - R.X ω ∂μ) = 0)

theorem NaturalMartingale.atom (h : NaturalMartingale P Q R S) :
    AtomMartingale P Q R S := by
  rcases h with ⟨h1,h2,h3,h4⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro o
    have hh := h1 {vo o} (measurableSet_singleton _)
    change (∫ ω in P.atom o, Q.X ω - P.X ω ∂μ) = 0 at hh
    rw [← hh]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (P.measurable_atom o)] with ω hw
    rw [show P.X ω = vo o from hw]
  · intro o
    have hh := h2 {vo o} (measurableSet_singleton _)
    change (∫ ω in P.atom o, R.X ω - P.X ω ∂μ) = 0 at hh
    rw [← hh]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (P.measurable_atom o)] with ω hw
    rw [show P.X ω = vo o from hw]
  · intro o a
    have hh := h3 ({(vo o, va a)}) (measurableSet_singleton _)
    have he : (fun ω => (P.X ω, Q.X ω)) ⁻¹' ({(vo o, va a)} : Set (ℝ × ℝ)) =
        P.atom o ∩ Q.atom a := by
      ext ω
      simp [AtomPartition.atom]
    rw [he] at hh
    rw [← hh]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem ((P.measurable_atom o).inter (Q.measurable_atom a))] with ω hw
    rw [show Q.X ω = va a from hw.2]
  · intro o b
    have hh := h4 ({(vo o, vb b)}) (measurableSet_singleton _)
    have he : (fun ω => (P.X ω, R.X ω)) ⁻¹' ({(vo o, vb b)} : Set (ℝ × ℝ)) =
        P.atom o ∩ R.atom b := by
      ext ω
      simp [AtomPartition.atom]
    rw [he] at hh
    rw [← hh]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem ((P.measurable_atom o).inter (R.measurable_atom b))] with ω hw
    rw [show R.X ω = vb b from hw.2]

/-- Every realization on any measurable probability space is ruled out.
The only Markov condition used is standard conditional independence on
the O,A,Z chain. No restriction on the sample space is present. -/
theorem stochastic_no_actual_process
    (P : AtomPartition (Fin 2) μ so) (Q : AtomPartition (Fin 1) μ sa)
    (R : AtomPartition (Fin 2) μ sb) (S : AtomPartition (Fin 2) μ sz)
    (ho : ∀ i, μ.real (P.atom i) = 1/2)
    (ha : μ.real (Q.atom 0) = 1)
    (hb : ∀ i, μ.real (R.atom i) = 1/2)
    (hz : ∀ i, μ.real (S.atom i) = 1/2)
    (hi : AEIncreasing P Q R S) (hm : ChainMarkov P S Q) : False := by
  apply s_no_increasing_markov (jointTable P Q R S)
  · refine ⟨joint_nonneg P Q R S, ?_, ?_, ?_, ?_⟩
    · simpa only [joint_margO] using ho
    · simpa only [joint_margA] using ha
    · simpa only [joint_margB] using hb
    · simpa only [joint_margZ] using hz
  · exact joint_increasing P Q R S hi
  · exact joint_markovA P Q R S hm

theorem martingale_no_actual_process
    (P : AtomPartition (Fin 3) μ mo) (Q : AtomPartition (Fin 2) μ ma)
    (R : AtomPartition (Fin 3) μ mb) (S : AtomPartition (Fin 3) μ mz)
    (ho : ∀ i, μ.real (P.atom i) = po i)
    (ha : ∀ i, μ.real (Q.atom i) = pa i)
    (hb : ∀ i, μ.real (R.atom i) = pb i)
    (hz : ∀ i, μ.real (S.atom i) = pz i)
    (hM : NaturalMartingale P Q R S) (hK : ChainMarkov P S Q) : False := by
  apply m_no_markov_martingale (jointTable P Q R S)
  · refine ⟨joint_nonneg P Q R S, ?_, ?_, ?_, ?_⟩
    · simpa only [joint_margO] using ho
    · simpa only [joint_margA] using ha
    · simpa only [joint_margB] using hb
    · simpa only [joint_margZ] using hz
  · exact joint_martingale P Q R S (hM.atom P Q R S)
  · exact joint_markovA P Q R S hK

/-- Correct atom probabilities summing to one imply the a.e. support;
this shows that AtomPartition imposes no extra restriction for the
prescribed real laws. -/
def AtomPartition.ofPointMasses {v : I → ℝ} [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (hm : Measurable X) (hi : Function.Injective v)
    (ht : ∑ i, μ.real {ω | X ω = v i} = 1) : AtomPartition I μ v := by
  classical
  let f : I → Set Ω := fun i => {ω | X ω = v i}
  have hdis : Pairwise (fun i j => Disjoint (f i) (f j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro ω h1 h2
    exact hij (hi ((show X ω = v i from h1).symm.trans (show X ω = v j from h2)))
  have hmf : ∀ i, MeasurableSet (f i) :=
    fun i => (measurableSet_singleton (v i)).preimage hm
  have heq : μ.real (⋃ i, f i) = 1 := (measureReal_iUnion_fintype hdis hmf).trans ht
  have hme : MeasurableSet (⋃ i, f i) := MeasurableSet.iUnion hmf
  have hzero : μ.real ((⋃ i, f i)ᶜ) = 0 := by
    rw [measureReal_compl hme, heq]
    simp [measureReal_def]
  refine ⟨X, hm, hi, ?_⟩
  rw [ae_iff]
  have he : {ω | ¬ ∃ i, X ω = v i} = (⋃ i, f i)ᶜ := by
    ext ω
    simp [f]
  rw [he]
  exact (measureReal_eq_zero_iff (by finiteness)).mp hzero

theorem AtomPartition.integrable_X {v : I → ℝ} (T : AtomPartition I μ v) :
    Integrable T.X μ := by
  classical
  let f : I → Ω → ℝ := fun i => (T.atom i).indicator (fun _ => v i)
  have heq : T.X =ᵐ[μ] (fun ω => ∑ i, f i ω) := by
    filter_upwards [T.supported] with ω hw
    obtain ⟨i, hi⟩ := hw
    rw [Finset.sum_eq_single i]
    · have hmem : ω ∈ T.atom i := hi
      simp [f, indicator_of_mem hmem, hi]
    · intro j _ hj
      have hnot : ω ∉ T.atom j := by
        intro hmem
        exact hj (T.inj_v ((show T.X ω = v j from hmem).symm.trans hi))
      simp [f, indicator_apply, hnot]
    · simp
  have hint : Integrable (fun ω => ∑ i, f i ω) μ :=
    integrable_finset_sum Finset.univ
      (fun i _ => (integrable_const (v i)).indicator (T.measurable_atom i))
  exact hint.congr heq.symm

/-- Decomposition of integrals over any event into its intersections
with the finite past partition. -/
theorem AtomPartition.integral_split {v : I → ℝ} (T : AtomPartition I μ v)
    (E : Set Ω) (hE : MeasurableSet E) (f : Ω → ℝ) (hf : Integrable f μ) :
    (∫ ω in E, f ω ∂μ) = ∑ i, (∫ ω in E ∩ T.atom i, f ω ∂μ) := by
  classical
  have heq : f =ᵐ[μ.restrict E] (fun ω => ∑ i, (T.atom i).indicator f ω) := by
    filter_upwards [ae_restrict_of_ae T.supported (s := E)] with ω hw
    obtain ⟨i, hi⟩ := hw
    rw [Finset.sum_eq_single i]
    · exact (indicator_of_mem (show ω ∈ T.atom i from hi) f).symm
    · intro j _ hj
      have hnot : ω ∉ T.atom j := by
        intro hmem
        exact hj (T.inj_v ((show T.X ω = v j from hmem).symm.trans hi))
      simp [indicator_apply, hnot]
    · simp
  rw [integral_congr_ae heq]
  rw [integral_finset_sum Finset.univ
    (fun i _ => hf.restrict.indicator (T.measurable_atom i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_indicator (T.measurable_atom i), Measure.restrict_restrict (T.measurable_atom i),
    inter_comm (T.atom i)]

/-- Integral test for one finite-valued past coordinate, deduced from
the atomwise equations. -/
theorem AtomPartition.past_test {J : Type} [Fintype J] {v : I → ℝ} {w : J → ℝ}
    (T : AtomPartition I μ v) (V : AtomPartition J μ w)
    (h : ∀ i, (∫ ω in T.atom i, V.X ω - v i ∂μ) = 0)
    (E : Set ℝ) (hE : MeasurableSet E) :
    (∫ ω in T.X ⁻¹' E, V.X ω - T.X ω ∂μ) = 0 := by
  classical
  rw [T.integral_split _ (hE.preimage T.measurable_X) (fun ω => V.X ω - T.X ω) (V.integrable_X.sub T.integrable_X)]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hv : v i ∈ E
  · have he : T.X ⁻¹' E ∩ T.atom i = T.atom i := by
      ext ω
      simp only [mem_inter_iff, mem_preimage, AtomPartition.atom, mem_setOf_eq, and_iff_right_iff_imp]
      intro hi
      rwa [hi]
    rw [he, ← h i]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (T.measurable_atom i)] with ω hw
    rw [show T.X ω = v i from hw]
  · have he : T.X ⁻¹' E ∩ T.atom i = ∅ := by
      ext ω
      simp only [mem_inter_iff, mem_preimage, AtomPartition.atom, mem_setOf_eq, mem_empty_iff_false]
      constructor
      · rintro ⟨he, hi⟩
        exact hv (hi ▸ he)
      · exact False.elim
    simp [he]

/-- Integral test for a two-coordinate finite-valued past. Both past
coordinates are used, not just the present. -/
theorem AtomPartition.pair_past_test {J K : Type} [Fintype J] [Fintype K]
    {v : I → ℝ} {w : J → ℝ} {u : K → ℝ}
    (T : AtomPartition I μ v) (V : AtomPartition J μ w)
    (W : AtomPartition K μ u)
    (h : ∀ i j, (∫ ω in T.atom i ∩ V.atom j, W.X ω - w j ∂μ) = 0)
    (E : Set (ℝ × ℝ)) (hE : MeasurableSet E) :
    (∫ ω in (fun ω => (T.X ω, V.X ω)) ⁻¹' E, W.X ω - V.X ω ∂μ) = 0 := by
  classical
  let D : Set Ω := (fun ω => (T.X ω, V.X ω)) ⁻¹' E
  have hD : MeasurableSet D := hE.preimage (T.measurable_X.prodMk V.measurable_X)
  have hf := W.integrable_X.sub V.integrable_X
  change (∫ ω in D, W.X ω - V.X ω ∂μ) = 0
  rw [T.integral_split D hD (fun ω => W.X ω - V.X ω) hf]
  apply Finset.sum_eq_zero
  intro i _
  rw [V.integral_split _ (hD.inter (T.measurable_atom i)) (fun ω => W.X ω - V.X ω) hf]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hv : (v i, w j) ∈ E
  · have he : D ∩ T.atom i ∩ V.atom j = T.atom i ∩ V.atom j := by
      ext ω
      simp only [D, mem_inter_iff, mem_preimage, AtomPartition.atom, mem_setOf_eq]
      constructor
      · rintro ⟨⟨_, hi⟩, hj⟩
        exact ⟨hi,hj⟩
      · rintro ⟨hi,hj⟩
        refine ⟨⟨?_,hi⟩,hj⟩
        rw [hi,hj]
        exact hv
    rw [he, ← h i j]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem ((T.measurable_atom i).inter (V.measurable_atom j))] with ω hw
    rw [show V.X ω = w j from hw.2]
  · have he : D ∩ T.atom i ∩ V.atom j = ∅ := by
      ext ω
      simp only [D, mem_inter_iff, mem_preimage, AtomPartition.atom, mem_setOf_eq, mem_empty_iff_false]
      constructor
      · rintro ⟨⟨he,hi⟩,hj⟩
        rw [hi,hj] at he
        exact hv he
      · exact False.elim
    simp [he]

theorem AtomMartingale.natural (h : AtomMartingale P Q R S) :
    NaturalMartingale P Q R S := by
  rcases h with ⟨h1,h2,h3,h4⟩
  exact ⟨P.past_test Q h1, P.past_test R h2,
    P.pair_past_test Q S h3, P.pair_past_test R S h4⟩

theorem atomMartingale_iff_natural :
    AtomMartingale P Q R S ↔ NaturalMartingale P Q R S :=
  ⟨fun h => h.natural P Q R S, fun h => h.atom P Q R S⟩

theorem joint_atom_martingale (h : Martingale (jointTable P Q R S) vo va vb vz) :
    AtomMartingale P Q R S := by
  rcases h with ⟨h1,h2,h3,h4⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro o
    rw [Q.integral_sub_const]
    simpa only [joint_oa] using h1 o
  · intro o
    rw [R.integral_sub_const]
    simpa only [joint_ob] using h2 o
  · intro o a
    rw [S.integral_sub_const]
    simpa only [joint_oaz] using h3 o a
  · intro o b
    rw [S.integral_sub_const]
    simpa only [joint_obz] using h4 o b

theorem joint_martingale_iff_natural :
    Martingale (jointTable P Q R S) vo va vb vz ↔ NaturalMartingale P Q R S :=
  ⟨fun h => (joint_atom_martingale P Q R S h).natural P Q R S,
   fun h => joint_martingale P Q R S (h.atom P Q R S)⟩

#print axioms stochastic_no_actual_process
#print axioms martingale_no_actual_process
end
end JuilletDiamond

