import Bridge
import Square

open BigOperators MeasureTheory Set Filter
namespace JuilletDiamond
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {O A B Z : Type} [Fintype O] [Fintype A] [Fintype B] [Fintype Z]
abbrev JointSpace (O A B Z : Type) := O × A × B × Z

local instance jointMeas : MeasurableSpace (JointSpace O A B Z) := ⊤

def tableMeasure (p : Table O A B Z) : Measure (JointSpace O A B Z) :=
  Measure.sum (fun i : JointSpace O A B Z =>
    ENNReal.ofReal (p i.1 i.2.1 i.2.2.1 i.2.2.2) • Measure.dirac i)

theorem tableMeasure_apply (p : Table O A B Z) (E : Set (JointSpace O A B Z)) :
    tableMeasure p E =
    ∑ i : JointSpace O A B Z, if i ∈ E then ENNReal.ofReal (p i.1 i.2.1 i.2.2.1 i.2.2.2) else 0 := by
  classical
  have hm : MeasurableSet E := trivial
  rw [tableMeasure, Measure.sum_apply _ hm, tsum_fintype]
  apply Finset.sum_congr rfl
  intro i _
  rw [Measure.smul_apply, Measure.dirac_apply' _ hm]
  simp [indicator_apply]

theorem tableMeasure_probability (p : Table O A B Z) (hn : Nonnegative p)
    (ht : total p = 1) : IsProbabilityMeasure (tableMeasure p) := by
  rw [isProbabilityMeasure_iff, tableMeasure_apply]
  simp only [mem_univ, if_true]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hn i.1 i.2.1 i.2.2.1 i.2.2.2)]
  simp only [Fintype.sum_prod_type]
  change ENNReal.ofReal (total p) = 1
  rw [ht, ENNReal.ofReal_one]

theorem tableMeasure_real_singleton (p : Table O A B Z) (hn : Nonnegative p)
    (o : O) (a : A) (b : B) (z : Z) :
    (tableMeasure p).real {(o,a,b,z)} = p o a b z := by
  classical
  rw [measureReal_def, tableMeasure_apply]
  simp [Finset.sum_ite_eq', ENNReal.toReal_ofReal (hn o a b z)]

def sampleO (p : Table O A B Z) {v : O → ℝ} (hi : Function.Injective v) :
    AtomPartition O (tableMeasure p) v :=
  ⟨fun i => v i.1, by intro E _; trivial, hi, Filter.Eventually.of_forall (fun i => ⟨i.1,rfl⟩)⟩
def sampleA (p : Table O A B Z) {v : A → ℝ} (hi : Function.Injective v) :
    AtomPartition A (tableMeasure p) v :=
  ⟨fun i => v i.2.1, by intro E _; trivial, hi, Filter.Eventually.of_forall (fun i => ⟨i.2.1,rfl⟩)⟩
def sampleB (p : Table O A B Z) {v : B → ℝ} (hi : Function.Injective v) :
    AtomPartition B (tableMeasure p) v :=
  ⟨fun i => v i.2.2.1, by intro E _; trivial, hi, Filter.Eventually.of_forall (fun i => ⟨i.2.2.1,rfl⟩)⟩
def sampleZ (p : Table O A B Z) {v : Z → ℝ} (hi : Function.Injective v) :
    AtomPartition Z (tableMeasure p) v :=
  ⟨fun i => v i.2.2.2, by intro E _; trivial, hi, Filter.Eventually.of_forall (fun i => ⟨i.2.2.2,rfl⟩)⟩

theorem tableMeasure_joint (p : Table O A B Z) (hn : Nonnegative p)
    {vo : O → ℝ} {va : A → ℝ} {vb : B → ℝ} {vz : Z → ℝ}
    (ho : Function.Injective vo) (ha : Function.Injective va)
    (hb : Function.Injective vb) (hz : Function.Injective vz) :
    jointTable (sampleO p ho) (sampleA p ha) (sampleB p hb) (sampleZ p hz) = p := by
  funext o a b z
  unfold jointTable
  have he : (sampleO p ho).atom o ∩ (sampleA p ha).atom a ∩
       (sampleB p hb).atom b ∩ (sampleZ p hz).atom z = {(o,a,b,z)} := by
    ext x
    rcases x with ⟨i,j,k,l⟩
    simp [AtomPartition.atom, sampleO, sampleA, sampleB, sampleZ, ho.eq_iff, ha.eq_iff, hb.eq_iff, hz.eq_iff, and_assoc]
  rw [he, tableMeasure_real_singleton p hn]

theorem tableMeasure_ae (p : Table O A B Z) (hn : Nonnegative p)
    (f : JointSpace O A B Z → Prop)
    (hf : ∀ i, 0 < p i.1 i.2.1 i.2.2.1 i.2.2.2 → f i) :
    ∀ᵐ i ∂tableMeasure p, f i := by
  classical
  rw [ae_iff, tableMeasure_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : f i
  · simp [hi]
  · have hzero : p i.1 i.2.1 i.2.2.1 i.2.2.2 = 0 := by
      by_contra hnz
      exact hi (hf i (lt_of_le_of_ne (hn i.1 i.2.1 i.2.2.1 i.2.2.2) (Ne.symm hnz)))
    simp [hi,hzero]

theorem tableMeasure_increasing (p : Table O A B Z) (hn : Nonnegative p)
    {vo : O → ℝ} {va : A → ℝ} {vb : B → ℝ} {vz : Z → ℝ}
    (ho : Function.Injective vo) (ha : Function.Injective va)
    (hb : Function.Injective vb) (hz : Function.Injective vz)
    (hi : Increasing p vo va vb vz) :
    AEIncreasing (sampleO p ho) (sampleA p ha) (sampleB p hb) (sampleZ p hz) :=
  tableMeasure_ae p hn _ (fun i h => hi i.1 i.2.1 i.2.2.1 i.2.2.2 h)

theorem so_inj : Function.Injective so := by
  intro i j h
  fin_cases i <;> fin_cases j <;> norm_num [so] at * <;> decide
theorem sa_inj : Function.Injective sa := by
  intro i j h
  exact Subsingleton.elim _ _
theorem sb_inj : Function.Injective sb := by
  intro i j h
  fin_cases i <;> fin_cases j <;> norm_num [sb] at * <;> decide
theorem sz_inj : Function.Injective sz := by
  intro i j h
  fin_cases i <;> fin_cases j <;> norm_num [sz] at * <;> decide
theorem mo_inj : Function.Injective mo := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp (disch := decide) [mo] at h <;> norm_num at h <;> decide
theorem ma_inj : Function.Injective ma := by
  intro i j h
  fin_cases i <;> fin_cases j <;> norm_num [ma] at * <;> decide
theorem mb_inj : Function.Injective mb := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp (disch := decide) [mb] at h <;> norm_num at h <;> decide
theorem mz_inj : Function.Injective mz := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp (disch := decide) [mz] at h <;> norm_num at h <;> decide

theorem sWitness_total : total sWitness = 1 := by
  change (∑ o, margO sWitness o) = 1
  simp [s_witness_realizes.2.1, Fin.sum_univ_two]

theorem mWitness_total : total mWitness = 1 := by
  change (∑ o, margO mWitness o) = 1
  norm_num [m_witness_realizes.2.1, Fin.sum_univ_three, po]
  simp (disch := decide)
  norm_num

def sP := sampleO sWitness so_inj
def sQ := sampleA sWitness sa_inj
def sR := sampleB sWitness sb_inj
def sS := sampleZ sWitness sz_inj
def mP := sampleO mWitness mo_inj
def mQ := sampleA mWitness ma_inj
def mR := sampleB mWitness mb_inj
def mS := sampleZ mWitness mz_inj

theorem stochastic_actual_realization :
    IsProbabilityMeasure (tableMeasure sWitness) ∧
    (∀ i, (tableMeasure sWitness).real (sP.atom i) = 1/2) ∧
    (tableMeasure sWitness).real (sQ.atom 0) = 1 ∧
    (∀ i, (tableMeasure sWitness).real (sR.atom i) = 1/2) ∧
    (∀ i, (tableMeasure sWitness).real (sS.atom i) = 1/2) ∧
    AEIncreasing sP sQ sR sS := by
  have hp := tableMeasure_probability sWitness s_witness_realizes.1 sWitness_total
  letI : IsProbabilityMeasure (tableMeasure sWitness) := hp
  have hj : jointTable sP sQ sR sS = sWitness := tableMeasure_joint _ s_witness_realizes.1 _ _ _ _
  rcases s_witness_realizes with ⟨hn,ho,ha,hb,hz⟩
  refine ⟨hp, ?_, ?_, ?_, ?_, tableMeasure_increasing _ hn _ _ _ _ s_witness_increasing⟩
  · intro i
    rw [← joint_margO sP sQ sR sS, hj]
    exact ho i
  · rw [← joint_margA sP sQ sR sS, hj]
    exact ha
  · intro i
    rw [← joint_margB sP sQ sR sS, hj]
    exact hb i
  · intro i
    rw [← joint_margZ sP sQ sR sS, hj]
    exact hz i

theorem martingale_actual_realization :
    IsProbabilityMeasure (tableMeasure mWitness) ∧
    (∀ i, (tableMeasure mWitness).real (mP.atom i) = po i) ∧
    (∀ i, (tableMeasure mWitness).real (mQ.atom i) = pa i) ∧
    (∀ i, (tableMeasure mWitness).real (mR.atom i) = pb i) ∧
    (∀ i, (tableMeasure mWitness).real (mS.atom i) = pz i) ∧
    NaturalMartingale mP mQ mR mS := by
  have hp := tableMeasure_probability mWitness m_witness_realizes.1 mWitness_total
  letI : IsProbabilityMeasure (tableMeasure mWitness) := hp
  have hj : jointTable mP mQ mR mS = mWitness := tableMeasure_joint _ m_witness_realizes.1 _ _ _ _
  rcases m_witness_realizes with ⟨hn,ho,ha,hb,hz⟩
  refine ⟨hp, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [← joint_margO mP mQ mR mS, hj]
    exact ho i
  · intro i
    rw [← joint_margA mP mQ mR mS, hj]
    exact ha i
  · intro i
    rw [← joint_margB mP mQ mR mS, hj]
    exact hb i
  · intro i
    rw [← joint_margZ mP mQ mR mS, hj]
    exact hz i
  · apply (joint_martingale_iff_natural mP mQ mR mS).mp
    rw [hj]
    exact m_witness_martingale

#print axioms stochastic_actual_realization
#print axioms martingale_actual_realization
end
end JuilletDiamond

