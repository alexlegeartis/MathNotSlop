import Infinite

set_option autoImplicit false
set_option maxHeartbeats 300000
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal BigOperators
namespace Branching
universe u
variable {Ω:Type u} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
variable {A:Offspring}

/-- The generation-ratio deviation from the offspring mean; the
zero-denominator value is immaterial on the positive-population event. -/
def ratio (A:Offspring) (X:ℕ→ℕ→Ω→ℕ) (z n:ℕ) (ω:Ω):ℝ:=
  (state X 0 z (n+1) ω:ℝ)/(state X 0 z n ω:ℝ)-mean A

def ratioBad (A:Offspring) (ε:ℝ) (X:ℕ→ℕ→Ω→ℕ) (z n:ℕ) (ω:Ω):Prop:=
  0<state X 0 z n ω ∧ ε < |ratio A X z n ω|

lemma full_part_sum (A:Offspring) {k:ℕ} (x:Row k):
    partSum (Y A) x k=(pop x:ℝ)-(k:ℝ)*mean A:=by
  have h:prefSet k k=Finset.univ:=by
    ext i
    simp [prefSet,i.isLt]
  unfold partSum Y pop
  rw [h,Finset.sum_sub_distrib,Finset.sum_const]
  simp [nsmul_eq_mul,Nat.cast_sum]

lemma ratio_marked (A:Offspring) (ε:ℝ) (X:ℕ→ℕ→Ω→ℕ) (z n:ℕ) (ω:Ω)
    (h:ratioBad A ε X z n ω):markedAt A ε X 0 z n ω:=by
  let k:=state X 0 z n ω
  let x:=readRow X n k ω
  have hk:0<k:=h.1
  have hkR:0<(k:ℝ):=by exact_mod_cast hk
  have hs:state X 0 z (n+1) ω=pop x:=by
    simp [state,k,x]
  have he:ratio A X z n ω=partSum (Y A) x k/(k:ℝ):=by
    unfold ratio
    rw [hs,full_part_sum]
    change (pop x:ℝ)/(k:ℝ)-mean A=((pop x:ℝ)-(k:ℝ)*mean A)/(k:ℝ)
    field_simp [hkR.ne']
  have hh:=h.2
  rw [he,abs_div,abs_of_pos hkR,lt_div_iff₀ hkR] at hh
  unfold markedAt
  rw [Nat.zero_add]
  exact ⟨hk,k,hk,le_rfl,hh⟩

lemma ratio_measurable (I:IIDArray A Ω μ) (z n:ℕ):
    Measurable (ratio A I.X z n):=by
  unfold ratio
  exact ((measurable_of_countable (fun k:ℕ=>(k:ℝ))).comp
      (state_measurable I.X I.measurable_X (n+1) 0 z)).div
      ((measurable_of_countable (fun k:ℕ=>(k:ℝ))).comp
      (state_measurable I.X I.measurable_X n 0 z)) |>.sub measurable_const

lemma ratioBad_measurable (I:IIDArray A Ω μ) (ε:ℝ) (z n:ℕ):
    MeasurableSet {ω|ratioBad A ε I.X z n ω}:=by
  have hm:MeasurableSet {ω|0<state I.X 0 z n ω}:=
    (state_measurable I.X I.measurable_X n 0 z) (Set.to_countable _).measurableSet
  exact hm.inter (measurableSet_lt measurable_const (continuous_abs.measurable.comp (ratio_measurable I z n)))

theorem actual_ratio_complete (I:IIDArray A Ω μ) (ε:ℝ) {t:E}
    (ht:0<t) (htt:t≠⊤)
    (hbound:∀ T z,expIter (stepKernel A) (markKernel A ε) t T z≤2):
    ∀ z:ℕ,(∑' n:ℕ,μ {ω|ratioBad A ε I.X z n ω})≤2/t:=by
  intro z
  exact (ENNReal.tsum_le_tsum (fun n=>measure_mono
    (fun ω h=>ratio_marked A ε I.X z n ω h))).trans (actual_complete I ε ht htt hbound z)

/-- If all sampled offspring counts are positive, the whole actual
trajectory, started from a positive ancestor count, stays positive. -/
lemma state_pos_of_offspring_pos (X:ℕ→ℕ→Ω→ℕ) (z:ℕ) (hz:0<z) (ω:Ω)
    (h:∀ n i:ℕ,X n i ω≠0):∀ n:ℕ,0<state X 0 z n ω:=by
  intro n
  induction n with
  | zero=>exact hz
  | succ n ih=>
    change 0<pop (readRow X (0+n) (state X 0 z n ω) ω)
    rw [Nat.zero_add]
    let k:=state X 0 z n ω
    let i:Fin k:=⟨0,ih⟩
    unfold pop
    have hl:readRow X n k ω i≤∑ j:Fin k,readRow X n k ω j:=
       Finset.single_le_sum (fun j _=>Nat.zero_le (readRow X n k ω j)) (Finset.mem_univ i)
    exact (Nat.pos_of_ne_zero (h n i)).trans_le hl

lemma zero_free_ae (I:IIDArray A Ω μ) (hp:A.p 0=0):
    ∀ᵐ ω ∂μ,∀ n i:ℕ,I.X n i ω≠0:=by
  apply ae_all_iff.mpr
  intro n
  apply ae_all_iff.mpr
  intro i
  apply ae_iff.mpr
  simpa using (I.coordinate_law n i 0).trans hp

lemma positive_state_ae (I:IIDArray A Ω μ) (hp:A.p 0=0) (z:ℕ) (hz:0<z) (n:ℕ):
    ∀ᵐ ω ∂μ,0<state I.X 0 z n ω:=
  (zero_free_ae I hp).mono (fun ω h=>state_pos_of_offspring_pos I.X z hz ω h n)

/-- Exact original separated Borel-set statement, with p₀=0 and one
ancestor. This follows from strict deviation at half the separation. -/
theorem original_borel (A:Offspring) (H:IIDFacts A) (I:IIDArray A Ω μ)
    (hp:A.p 0=0) (ε:ℝ) (hε:0<ε) (S:Set ℝ) (hS:MeasurableSet S)
    (hsep:∀ s∈S,ε≤|s|):
    (∑' n:ℕ,μ {ω|ratio A I.X 1 n ω∈S})<⊤:=by
  obtain ⟨r,hr,hr2,δ,M,t,hδ,hδt,hM,ht,htt,hgrow,hreward,hbound⟩:=
    actual_marked_bound A H (show 0<ε/2 by positivity)
  have hrbound:=actual_ratio_complete I (ε/2) ht htt hbound 1
  have hone:∀ n:ℕ,μ {ω|ratio A I.X 1 n ω∈S}≤μ {ω|ratioBad A (ε/2) I.X 1 n ω}:=by
    intro n
    have hnull:μ {ω|¬0<state I.X 0 1 n ω}=0:=
      ae_iff.mp (positive_state_ae I hp 1 (by norm_num) n)
    have hsub:{ω|ratio A I.X 1 n ω∈S}⊆
      {ω|ratioBad A (ε/2) I.X 1 n ω}∪{ω|¬0<state I.X 0 1 n ω}:=by
      intro ω hω
      by_cases hpos:0<state I.X 0 1 n ω
      · exact Or.inl ⟨hpos,lt_of_lt_of_le (by linarith) (hsep _ hω)⟩
      · exact Or.inr hpos
    calc
      _≤_:=measure_mono hsub
      _≤μ {ω|ratioBad A (ε/2) I.X 1 n ω}+μ {ω|¬0<state I.X 0 1 n ω}:=measure_union_le _ _
      _=_:=by rw [hnull,add_zero]
  exact ((ENNReal.tsum_le_tsum hone).trans hrbound).trans_lt
    (ENNReal.div_lt_top (by norm_num) ht.ne')

/-- The actual conditional deviation probabilities given a positive
population are summable from every strictly positive initial state. -/
theorem conditional_complete (A:Offspring) (H:IIDFacts A) (I:IIDArray A Ω μ)
    (ε:ℝ) (hε:0<ε):
    ∃ C:E,C≠⊤ ∧ ∀ z:ℕ,0<z→
      (∑' n:ℕ,μ {ω|ratioBad A ε I.X z n ω}/μ {ω|0<state I.X 0 z n ω})≤C:=by
  obtain ⟨r,hr,hr2,δ,M,t,hδ,hδt,hM,ht,htt,hgrow,hreward,hbound⟩:=actual_marked_bound A H hε
  refine ⟨(2/t)*δ⁻¹,ENNReal.mul_ne_top (ENNReal.div_ne_top (by norm_num) ht.ne')
    (ENNReal.inv_ne_top.mpr hδ.ne'),?_⟩
  intro z hz
  have hs:=actual_survival_lower I hr hgrow z hz
  calc
    _≤∑' n:ℕ,μ {ω|ratioBad A ε I.X z n ω}*δ⁻¹:=by
      apply ENNReal.tsum_le_tsum
      intro n
      rw [div_eq_mul_inv]
      exact mul_le_mul' le_rfl (ENNReal.inv_le_inv.mpr (hs n))
    _=(∑' n:ℕ,μ {ω|ratioBad A ε I.X z n ω})*δ⁻¹:=ENNReal.tsum_mul_right
    _≤_:=mul_le_mul' (actual_ratio_complete I ε ht htt hbound z) le_rfl

#print axioms ratio_marked
#print axioms actual_ratio_complete
#print axioms original_borel
#print axioms conditional_complete
end Branching
